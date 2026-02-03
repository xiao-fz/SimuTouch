import tkinter as tk
from tkinter import ttk, filedialog, messagebox, simpledialog
import threading
import time
import random
import pyperclip
import re
import os
from PIL import Image, ImageTk, ImageGrab
import cv2
import numpy as np
import shutil
import ctypes
from ctypes import wintypes

user32 = ctypes.windll.user32
kernel32 = ctypes.windll.kernel32

MOUSEEVENTF_LEFTDOWN = 0x0002
MOUSEEVENTF_LEFTUP = 0x0004
MOUSEEVENTF_RIGHTDOWN = 0x0008
MOUSEEVENTF_RIGHTUP = 0x0010
MOUSEEVENTF_MIDDLEDOWN = 0x0020
MOUSEEVENTF_MIDDLEUP = 0x0040
MOUSEEVENTF_MOVE = 0x0001
MOUSEEVENTF_ABSOLUTE = 0x8000

KEYEVENTF_KEYUP = 0x0002

INPUT_MOUSE = 0
INPUT_KEYBOARD = 1
INPUT_HARDWARE = 2

VK_CODES = {
    'backspace': 0x08,
    'tab': 0x09,
    'enter': 0x0D,
    'shift': 0x10,
    'ctrl': 0x11,
    'alt': 0x12,
    'pause': 0x13,
    'capslock': 0x14,
    'esc': 0x1B,
    'space': 0x20,
    'pageup': 0x21,
    'pagedown': 0x22,
    'end': 0x23,
    'home': 0x24,
    'left': 0x25,
    'up': 0x26,
    'right': 0x27,
    'down': 0x28,
    'printscreen': 0x2C,
    'insert': 0x2D,
    'delete': 0x2E,
    'f1': 0x70,
    'f2': 0x71,
    'f3': 0x72,
    'f4': 0x73,
    'f5': 0x74,
    'f6': 0x75,
    'f7': 0x76,
    'f8': 0x77,
    'f9': 0x78,
    'f10': 0x79,
    'f11': 0x7A,
    'f12': 0x7B,
    'numlock': 0x90,
    'scrolllock': 0x91,
    'win': 0x5B,
    'apps': 0x5D,
}

for i in range(ord('A'), ord('Z') + 1):
    VK_CODES[chr(i).lower()] = i

for i in range(10):
    VK_CODES[str(i)] = ord(str(i))


class MOUSEINPUT(ctypes.Structure):
    _fields_ = [
        ('dx', wintypes.LONG),
        ('dy', wintypes.LONG),
        ('mouseData', wintypes.DWORD),
        ('dwFlags', wintypes.DWORD),
        ('time', wintypes.DWORD),
        ('dwExtraInfo', ctypes.POINTER(wintypes.ULONG))
    ]


class KEYBDINPUT(ctypes.Structure):
    _fields_ = [
        ('wVk', wintypes.WORD),
        ('wScan', wintypes.WORD),
        ('dwFlags', wintypes.DWORD),
        ('time', wintypes.DWORD),
        ('dwExtraInfo', ctypes.POINTER(wintypes.ULONG))
    ]


class HARDWAREINPUT(ctypes.Structure):
    _fields_ = [
        ('uMsg', wintypes.DWORD),
        ('wParamL', wintypes.WORD),
        ('wParamH', wintypes.WORD)
    ]


class INPUT_UNION(ctypes.Union):
    _fields_ = [
        ('mi', MOUSEINPUT),
        ('ki', KEYBDINPUT),
        ('hi', HARDWAREINPUT)
    ]


class INPUT(ctypes.Structure):
    _fields_ = [
        ('type', wintypes.DWORD),
        ('union', INPUT_UNION)
    ]


def send_mouse_event(flags, x=None, y=None):
    if x is not None and y is not None:
        if flags & MOUSEEVENTF_ABSOLUTE:
            screen_width = user32.GetSystemMetrics(0)
            screen_height = user32.GetSystemMetrics(1)
            x = int(x * 65535 / screen_width)
            y = int(y * 65535 / screen_height)
        else:
            flags &= ~MOUSEEVENTF_ABSOLUTE

        mouse_input = INPUT(
            type=INPUT_MOUSE,
            union=INPUT_UNION(
                mi=MOUSEINPUT(
                    dx=x,
                    dy=y,
                    mouseData=0,
                    dwFlags=flags,
                    time=0,
                    dwExtraInfo=None
                )
            )
        )
    else:
        mouse_input = INPUT(
            type=INPUT_MOUSE,
            union=INPUT_UNION(
                mi=MOUSEINPUT(
                    dx=0,
                    dy=0,
                    mouseData=0,
                    dwFlags=flags,
                    time=0,
                    dwExtraInfo=None
                )
            )
        )

    ctypes.windll.user32.SendInput(1, ctypes.byref(mouse_input), ctypes.sizeof(INPUT))


def send_key_event(vk_code, is_keyup=False):
    flags = KEYEVENTF_KEYUP if is_keyup else 0
    key_input = INPUT(
        type=INPUT_KEYBOARD,
        union=INPUT_UNION(
            ki=KEYBDINPUT(
                wVk=vk_code,
                wScan=0,
                dwFlags=flags,
                time=0,
                dwExtraInfo=None
            )
        )
    )
    ctypes.windll.user32.SendInput(1, ctypes.byref(key_input), ctypes.sizeof(INPUT))


def get_cursor_pos():
    point = wintypes.POINT()
    user32.GetCursorPos(ctypes.byref(point))
    return point.x, point.y


def is_combo_pressed(combo_key):
    if '+' not in combo_key:
        if combo_key in VK_CODES:
            vk_code = VK_CODES[combo_key]
        else:
            vk_code = ord(combo_key.upper())
        return bool(user32.GetAsyncKeyState(vk_code) & 0x8000)

    keys = combo_key.split('+')
    for key in keys:
        key = key.strip()
        if key in VK_CODES:
            vk_code = VK_CODES[key]
        else:
            vk_code = ord(key.upper())

        if not (user32.GetAsyncKeyState(vk_code) & 0x8000):
            return False
    return True


class ScreenshotWindow(tk.Toplevel):
    def __init__(self, parent, title_text="拖拽选择区域，ESC取消"):
        super().__init__(parent)
        self.parent = parent
        self.region = None
        self.attributes("-fullscreen", True)
        self.attributes("-alpha", 0.3)
        self.attributes("-topmost", True)
        self.configure(bg='black')
        self.start_x = None
        self.start_y = None
        self.current_x = None
        self.current_y = None
        self.rect = None

        self.canvas = tk.Canvas(self, cursor="cross", highlightthickness=0, bg='black')
        self.canvas.pack(fill=tk.BOTH, expand=True)
        self.canvas.bind("<ButtonPress-1>", self.on_button_press)
        self.canvas.bind("<B1-Motion>", self.on_mouse_drag)
        self.canvas.bind("<ButtonRelease-1>", self.on_button_release)
        self.bind("<Escape>", lambda e: self.destroy())
        self.canvas.create_text(
            self.winfo_screenwidth() // 2, 30,
            text=title_text,
            fill="white",
            font=("Arial", 16)
        )

    def on_button_press(self, event):
        self.start_x = event.x
        self.start_y = event.y
        self.rect = self.canvas.create_rectangle(
            self.start_x, self.start_y, self.start_x, self.start_y,
            outline='red', width=2, fill=''
        )

    def on_mouse_drag(self, event):
        self.current_x, self.current_y = event.x, event.y
        self.canvas.coords(self.rect, self.start_x, self.start_y, self.current_x, self.current_y)

    def on_button_release(self, event):
        if self.start_x is not None and self.start_y is not None:
            x1, y1 = min(self.start_x, event.x), min(self.start_y, event.y)
            x2, y2 = max(self.start_x, event.x), max(self.start_y, event.y)
            if abs(x2 - x1) > 10 and abs(y2 - y1) > 10:
                self.region = (x1, y1, x2, y2)
                self.destroy()
            else:
                messagebox.showwarning("警告", "选择区域太小")
                self.destroy()


class RegionSelectionWindow(ScreenshotWindow):
    def __init__(self, parent):
        super().__init__(parent, "拖拽选择搜索区域，ESC取消")


class ImageRecognitionDialog(tk.Toplevel):
    def __init__(self, parent):
        super().__init__(parent)
        self.title("图片识别设置")
        self.geometry("520x700")
        self.parent = parent
        self.result = None
        self.template_image = None
        self.is_testing = False
        self._is_destroyed = False
        self.temp_screenshot_file = None

        canvas = tk.Canvas(self)
        scrollbar = ttk.Scrollbar(self, orient="vertical", command=canvas.yview)
        self.scrollable_frame = ttk.Frame(canvas)

        self.scrollable_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )

        canvas.create_window((0, 0), window=self.scrollable_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)

        input_frame = ttk.Frame(self.scrollable_frame)
        input_frame.pack(pady=20, padx=20, fill=tk.BOTH, expand=True)

        ttk.Label(input_frame, text="模板图片获取:").grid(row=0, column=0, sticky=tk.W, pady=5)
        screenshot_frame = ttk.Frame(input_frame)
        screenshot_frame.grid(row=0, column=1, columnspan=2, sticky=tk.W, pady=5)
        ttk.Button(screenshot_frame, text="截图获取", command=self.start_screenshot).pack(side=tk.LEFT, padx=5)
        self.screenshot_status = ttk.Label(screenshot_frame, text="未截图", foreground="gray")
        self.screenshot_status.pack(side=tk.LEFT, padx=5)

        ttk.Label(input_frame, text="或选择文件:").grid(row=1, column=0, sticky=tk.W, pady=5)
        file_frame = ttk.Frame(input_frame)
        file_frame.grid(row=1, column=1, columnspan=2, sticky=tk.W, pady=5)
        self.template_path_entry = ttk.Entry(file_frame, width=25)
        self.template_path_entry.pack(side=tk.LEFT, padx=5)
        ttk.Button(file_frame, text="浏览", command=self.browse_template).pack(side=tk.LEFT, padx=5)

        ttk.Label(input_frame, text="截图模式:").grid(row=2, column=0, sticky=tk.W, pady=5)
        self.screenshot_mode = tk.StringVar(value="fullscreen")
        mode_frame = ttk.Frame(input_frame)
        mode_frame.grid(row=2, column=1, columnspan=2, sticky=tk.W, pady=5)
        ttk.Radiobutton(mode_frame, text="全屏截图", variable=self.screenshot_mode,
                        value="fullscreen", command=self.on_mode_changed).pack(side=tk.LEFT, padx=2)
        ttk.Radiobutton(mode_frame, text="区域截图", variable=self.screenshot_mode,
                        value="region", command=self.on_mode_changed).pack(side=tk.LEFT, padx=2)
        ttk.Radiobutton(mode_frame, text="坐标截图", variable=self.screenshot_mode,
                        value="coordinates", command=self.on_mode_changed).pack(side=tk.LEFT, padx=2)

        ttk.Label(input_frame, text="搜索区域:").grid(row=3, column=0, sticky=tk.W, pady=5)
        self.region_button = ttk.Button(input_frame, text="选择区域", command=self.select_region, width=10)
        self.region_button.grid(row=3, column=1, sticky=tk.W, pady=5)
        self.region_label = ttk.Label(input_frame, text="未选择", foreground="gray")
        self.region_label.grid(row=3, column=2, sticky=tk.W, padx=5, pady=5)

        ttk.Label(input_frame, text="坐标范围:").grid(row=4, column=0, sticky=tk.W, pady=5)
        coord_frame = ttk.Frame(input_frame)
        coord_frame.grid(row=4, column=1, columnspan=3, sticky=tk.W, pady=5)
        ttk.Label(coord_frame, text="左:").pack(side=tk.LEFT)
        self.coord_left = ttk.Entry(coord_frame, width=6)
        self.coord_left.insert(0, "0")
        self.coord_left.pack(side=tk.LEFT, padx=2)
        ttk.Label(coord_frame, text="上:").pack(side=tk.LEFT)
        self.coord_top = ttk.Entry(coord_frame, width=6)
        self.coord_top.insert(0, "0")
        self.coord_top.pack(side=tk.LEFT, padx=2)
        ttk.Label(coord_frame, text="右:").pack(side=tk.LEFT)
        self.coord_right = ttk.Entry(coord_frame, width=6)
        self.coord_right.insert(0, "1920")
        self.coord_right.pack(side=tk.LEFT, padx=2)
        ttk.Label(coord_frame, text="下:").pack(side=tk.LEFT)
        self.coord_bottom = ttk.Entry(coord_frame, width=6)
        self.coord_bottom.insert(0, "1080")
        self.coord_bottom.pack(side=tk.LEFT, padx=2)

        ttk.Label(input_frame, text="匹配阈值(0.7-0.95):").grid(row=5, column=0, sticky=tk.W, pady=5)
        self.threshold_entry = ttk.Entry(input_frame, width=15)
        self.threshold_entry.insert(0, "0.8")
        self.threshold_entry.grid(row=5, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="重试间隔(秒):").grid(row=6, column=0, sticky=tk.W, pady=5)
        self.retry_interval_entry = ttk.Entry(input_frame, width=15)
        self.retry_interval_entry.insert(0, "1")
        self.retry_interval_entry.grid(row=6, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="重试次数(0=无限):").grid(row=7, column=0, sticky=tk.W, pady=5)
        self.retry_entry = ttk.Entry(input_frame, width=15)
        self.retry_entry.insert(0, "0")
        self.retry_entry.grid(row=7, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="移动偏差(像素):").grid(row=8, column=0, sticky=tk.W, pady=5)
        self.deviation_entry = ttk.Entry(input_frame, width=15)
        self.deviation_entry.insert(0, "0")
        self.deviation_entry.grid(row=8, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="移动时间(秒):").grid(row=9, column=0, sticky=tk.W, pady=5)
        self.duration_entry = ttk.Entry(input_frame, width=15)
        self.duration_entry.insert(0, "0")
        self.duration_entry.grid(row=9, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="相对移动:").grid(row=10, column=0, sticky=tk.W, pady=5)
        self.relative_var = tk.BooleanVar(value=False)
        self.relative_check = ttk.Checkbutton(input_frame, variable=self.relative_var,
                                              command=self.on_relative_changed)
        self.relative_check.grid(row=10, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="参考点模式:").grid(row=11, column=0, sticky=tk.W, pady=5)
        self.ref_mode_var = tk.StringVar(value="current")
        ref_mode_frame = ttk.Frame(input_frame)
        ref_mode_frame.grid(row=11, column=1, columnspan=2, sticky=tk.W, pady=5)
        ttk.Radiobutton(ref_mode_frame, text="当前鼠标位置", variable=self.ref_mode_var,
                        value="current", command=self.on_ref_mode_changed).pack(side=tk.LEFT, padx=2)
        ttk.Radiobutton(ref_mode_frame, text="固定坐标", variable=self.ref_mode_var,
                        value="fixed", command=self.on_ref_mode_changed).pack(side=tk.LEFT, padx=2)

        ttk.Label(input_frame, text="固定X坐标:").grid(row=12, column=0, sticky=tk.W, pady=5)
        fixed_x_frame = ttk.Frame(input_frame)
        fixed_x_frame.grid(row=12, column=1, sticky=tk.W, pady=5)
        self.fixed_x_entry = ttk.Entry(fixed_x_frame, width=10)
        self.fixed_x_entry.insert(0, "960")
        self.fixed_x_entry.pack(side=tk.LEFT, padx=2)
        ttk.Button(fixed_x_frame, text="获取当前", width=8,
                   command=lambda: self.get_current_coord('x')).pack(side=tk.LEFT, padx=2)

        ttk.Label(input_frame, text="固定Y坐标:").grid(row=13, column=0, sticky=tk.W, pady=5)
        fixed_y_frame = ttk.Frame(input_frame)
        fixed_y_frame.grid(row=13, column=1, sticky=tk.W, pady=5)
        self.fixed_y_entry = ttk.Entry(fixed_y_frame, width=10)
        self.fixed_y_entry.insert(0, "540")
        self.fixed_y_entry.pack(side=tk.LEFT, padx=2)
        ttk.Button(fixed_y_frame, text="获取当前", width=8,
                   command=lambda: self.get_current_coord('y')).pack(side=tk.LEFT, padx=2)

        ttk.Label(input_frame, text="X倍率:").grid(row=14, column=0, sticky=tk.W, pady=5)
        self.scale_x_entry = ttk.Entry(input_frame, width=15)
        self.scale_x_entry.insert(0, "1.0")
        self.scale_x_entry.grid(row=14, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="Y倍率:").grid(row=15, column=0, sticky=tk.W, pady=5)
        self.scale_y_entry = ttk.Entry(input_frame, width=15)
        self.scale_y_entry.insert(0, "1.0")
        self.scale_y_entry.grid(row=15, column=1, sticky=tk.W, pady=5)

        ttk.Label(input_frame, text="图片预览:").grid(row=16, column=0, sticky=tk.W, pady=5)
        self.preview_frame = ttk.Frame(input_frame, width=100, height=100, relief="solid")
        self.preview_frame.grid(row=16, column=1, columnspan=2, sticky=tk.W, pady=5)
        self.preview_frame.grid_propagate(False)
        self.preview_label = ttk.Label(self.preview_frame, text="无预览")
        self.preview_label.pack(expand=True)

        button_frame = ttk.Frame(self.scrollable_frame)
        button_frame.pack(pady=10)
        self.test_button = ttk.Button(button_frame, text="测试识别", command=self.test_recognition)
        self.test_button.pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="确定", command=self.ok).pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="取消", command=self.cancel).pack(side=tk.LEFT, padx=5)

        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)

        self.transient(parent)
        self.grab_set()
        self.center_window()

        self.region_coords = None
        self.on_mode_changed()
        self.on_relative_changed()
        self.on_ref_mode_changed()

    def on_mode_changed(self):
        if self._is_destroyed:
            return
        mode = self.screenshot_mode.get()
        if mode == "fullscreen":
            self.region_button.config(state="disabled")
            self.region_label.config(text="全屏搜索")
            self.coord_left.config(state="disabled")
            self.coord_top.config(state="disabled")
            self.coord_right.config(state="disabled")
            self.coord_bottom.config(state="disabled")
        elif mode == "region":
            self.region_button.config(state="normal")
            if self.region_coords:
                x1, y1, x2, y2 = self.region_coords
                self.region_label.config(text=f"{x1},{y1}-{x2},{y2}")
            else:
                self.region_label.config(text="未选择")
            self.coord_left.config(state="disabled")
            self.coord_top.config(state="disabled")
            self.coord_right.config(state="disabled")
            self.coord_bottom.config(state="disabled")
        elif mode == "coordinates":
            self.region_button.config(state="disabled")
            self.region_label.config(text="坐标搜索")
            self.coord_left.config(state="normal")
            self.coord_top.config(state="normal")
            self.coord_right.config(state="normal")
            self.coord_bottom.config(state="normal")

    def select_region(self):
        if self._is_destroyed:
            return
        self.withdraw()
        region_window = RegionSelectionWindow(self)
        self.wait_window(region_window)
        if hasattr(region_window, 'region') and region_window.region:
            self.region_coords = region_window.region
            x1, y1, x2, y2 = self.region_coords
            self.region_label.config(text=f"{x1},{y1}-{x2},{y2}")
        self.deiconify()

    def get_current_coord(self, coord_type):
        if self._is_destroyed:
            return
        x, y = get_cursor_pos()
        if coord_type == 'x':
            self.fixed_x_entry.delete(0, tk.END)
            self.fixed_x_entry.insert(0, str(x))
        else:
            self.fixed_y_entry.delete(0, tk.END)
            self.fixed_y_entry.insert(0, str(y))

    def on_relative_changed(self):
        if self._is_destroyed:
            return
        if self.relative_var.get():
            self.scale_x_entry.config(state="normal")
            self.scale_y_entry.config(state="normal")
            self.on_ref_mode_changed()
        else:
            self.scale_x_entry.config(state="disabled")
            self.scale_y_entry.config(state="disabled")
            self.fixed_x_entry.config(state="disabled")
            self.fixed_y_entry.config(state="disabled")

    def on_ref_mode_changed(self):
        if self._is_destroyed:
            return
        if self.relative_var.get() and self.ref_mode_var.get() == "fixed":
            self.fixed_x_entry.config(state="normal")
            self.fixed_y_entry.config(state="normal")
        else:
            self.fixed_x_entry.config(state="disabled")
            self.fixed_y_entry.config(state="disabled")

    def center_window(self):
        if self._is_destroyed:
            return
        self.update_idletasks()
        width = min(self.winfo_width(), 520)
        height = min(self.winfo_height(), 700)
        x = (self.winfo_screenwidth() // 2) - (width // 2)
        y = (self.winfo_screenheight() // 2) - (height // 2)
        self.geometry(f'{width}x{height}+{x}+{y}')

    def start_screenshot(self):
        if self._is_destroyed:
            return
        self.withdraw()
        screenshot_window = ScreenshotWindow(self, "拖拽选择模板区域，ESC取消")
        self.wait_window(screenshot_window)
        if hasattr(screenshot_window, 'region') and screenshot_window.region:
            x1, y1, x2, y2 = screenshot_window.region
            screenshot = ImageGrab.grab(bbox=(x1, y1, x2, y2))

            if self.temp_screenshot_file and os.path.exists(self.temp_screenshot_file):
                try:
                    os.remove(self.temp_screenshot_file)
                except:
                    pass

            timestamp = int(time.time() * 1000)
            random_suffix = random.randint(1000, 9999)
            self.temp_screenshot_file = f"temp_screenshot_{timestamp}_{random_suffix}.png"

            screenshot.save(self.temp_screenshot_file)
            self.template_path_entry.delete(0, tk.END)
            self.template_path_entry.insert(0, self.temp_screenshot_file)
            self.screenshot_status.config(text="已截图", foreground="green")
            try:
                self.template_image = cv2.imread(self.temp_screenshot_file)
                if self.template_image is not None:
                    self.show_image_preview(self.temp_screenshot_file)
                else:
                    messagebox.showerror("错误", "无法加载截图")
            except Exception as e:
                messagebox.showerror("错误", f"加载截图失败: {e}")
        self.deiconify()

    def show_image_preview(self, image_path):
        if self._is_destroyed:
            return
        try:
            image = Image.open(image_path)
            image.thumbnail((90, 90))
            photo = ImageTk.PhotoImage(image)
            self.preview_label.config(image=photo)
            self.preview_label.image = photo
        except Exception as e:
            self.preview_label.config(text="预览失败")

    def browse_template(self):
        if self._is_destroyed:
            return
        file_path = filedialog.askopenfilename(
            title="选择模板图片",
            filetypes=[("图片文件", "*.png *.jpg *.jpeg *.bmp *.tiff")]
        )
        if file_path:
            if self.temp_screenshot_file and os.path.exists(self.temp_screenshot_file):
                try:
                    os.remove(self.temp_screenshot_file)
                except:
                    pass

            self.template_path_entry.delete(0, tk.END)
            self.template_path_entry.insert(0, file_path)
            try:
                self.template_image = cv2.imread(file_path)
                if self.template_image is None:
                    messagebox.showerror("错误", "无法加载图片")
                    return
                self.show_image_preview(file_path)
                self.screenshot_status.config(text="已选择文件", foreground="blue")
            except Exception as e:
                messagebox.showerror("错误", f"加载图片失败: {e}")

    def find_image_in_screenshot(self, screenshot, threshold, template_image, region=None):
        screenshot_cv = cv2.cvtColor(np.array(screenshot), cv2.COLOR_RGB2BGR)

        if template_image is None:
            return None

        result = cv2.matchTemplate(screenshot_cv, template_image, cv2.TM_CCOEFF_NORMED)
        min_val, max_val, min_loc, max_loc = cv2.minMaxLoc(result)

        if max_val >= threshold:
            top_left = max_loc
            h, w = template_image.shape[:2]

            if region:
                center_x = region[0] + top_left[0] + w // 2
                center_y = region[1] + top_left[1] + h // 2
            else:
                center_x = top_left[0] + w // 2
                center_y = top_left[1] + h // 2

            return center_x, center_y
        return None

    def test_recognition(self):
        if self._is_destroyed:
            return
        if self.template_image is None:
            messagebox.showwarning("警告", "请先选择模板图片")
            return
        if self.is_testing:
            return

        self.is_testing = True
        if hasattr(self, 'test_button'):
            self.test_button.config(state="disabled")

        def recognition_thread():
            try:
                threshold = float(self.threshold_entry.get())
                max_retries = int(self.retry_entry.get())
                retry_interval = float(self.retry_interval_entry.get())
                relative = self.relative_var.get()
                ref_mode = self.ref_mode_var.get()
                fixed_x = int(self.fixed_x_entry.get())
                fixed_y = int(self.fixed_y_entry.get())
                scale_x = float(self.scale_x_entry.get())
                scale_y = float(self.scale_y_entry.get())
                deviation = int(self.deviation_entry.get())
                duration = float(self.duration_entry.get())
                screenshot_mode = self.screenshot_mode.get()

                template_image = self.template_image
                if template_image is None:
                    if not self._is_destroyed and self.parent.winfo_exists():
                        self.parent.after(0, lambda: messagebox.showwarning("警告", "模板图片无效"))
                    return

                region = None
                if screenshot_mode == "region" and self.region_coords:
                    x1, y1, x2, y2 = self.region_coords
                    region = (x1, y1, x2, y2)
                elif screenshot_mode == "coordinates":
                    left = int(self.coord_left.get())
                    top = int(self.coord_top.get())
                    right = int(self.coord_right.get())
                    bottom = int(self.coord_bottom.get())
                    if right > left and bottom > top:
                        region = (left, top, right, bottom)

                attempt = 0
                while not self._is_destroyed and self.is_testing:
                    attempt += 1
                    try:
                        if region:
                            screenshot = ImageGrab.grab(bbox=region)
                        else:
                            screenshot = ImageGrab.grab()

                        result = self.find_image_in_screenshot(screenshot, threshold, template_image, region)

                        if result:
                            x, y = result

                            if deviation > 0:
                                x += random.randint(-deviation, deviation)
                                y += random.randint(-deviation, deviation)

                            if relative:
                                if ref_mode == "fixed":
                                    current_x, current_y = get_cursor_pos()
                                    dx = x - fixed_x
                                    dy = y - fixed_y
                                    offset_x = dx * scale_x
                                    offset_y = dy * scale_y

                                    new_x = current_x + int(offset_x)
                                    new_y = current_y + int(offset_y)

                                    send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, new_x, new_y)

                                    info_msg = f"找到目标位置: ({x}, {y})"
                                    if ref_mode == "fixed":
                                        info_msg += f"\n固定坐标: ({fixed_x}, {fixed_y})"
                                    if not self._is_destroyed and self.parent.winfo_exists():
                                        self.parent.after(0, lambda msg=info_msg: messagebox.showinfo("测试成功", msg))
                                else:
                                    current_x, current_y = get_cursor_pos()
                                    offset_x = (x - current_x) * scale_x
                                    offset_y = (y - current_y) * scale_y

                                    new_x = current_x + int(offset_x)
                                    new_y = current_y + int(offset_y)

                                    send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, new_x, new_y)

                                    if not self._is_destroyed and self.parent.winfo_exists():
                                        self.parent.after(0, lambda: messagebox.showinfo("测试成功",
                                                                                         f"找到目标位置: ({x}, {y})"))

                            else:
                                send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, x, y)
                                if not self._is_destroyed and self.parent.winfo_exists():
                                    self.parent.after(0, lambda: messagebox.showinfo("测试成功",
                                                                                     f"找到目标位置: ({x}, {y})"))

                            break
                        else:
                            if max_retries > 0 and attempt >= max_retries:
                                if not self._is_destroyed and self.parent.winfo_exists():
                                    self.parent.after(0, lambda: messagebox.showwarning("测试失败", "未找到匹配的图片"))
                                break
                            time.sleep(retry_interval)
                    except Exception as e:
                        if max_retries > 0 and attempt >= max_retries:
                            if not self._is_destroyed and self.parent.winfo_exists():
                                self.parent.after(0, lambda: messagebox.showerror("错误", f"测试识别失败: {e}"))
                            break
                        time.sleep(retry_interval)
            except Exception as e:
                if not self._is_destroyed and self.parent.winfo_exists():
                    self.parent.after(0, lambda: messagebox.showerror("错误", f"参数错误: {e}"))
            finally:
                if not self._is_destroyed and self.winfo_exists():
                    self.after(0, self._on_test_complete)

        thread = threading.Thread(target=recognition_thread, daemon=True)
        thread.start()

    def _on_test_complete(self):
        if not self._is_destroyed and self.winfo_exists():
            self.is_testing = False
            if hasattr(self, 'test_button') and self.test_button.winfo_exists():
                self.test_button.config(state="normal")

    def ok(self):
        try:
            if self._is_destroyed:
                return
            if self.template_image is None:
                messagebox.showerror("错误", "请先选择模板图片")
                return

            template_path = self.template_path_entry.get()

            if template_path and template_path.startswith("temp_screenshot_"):
                timestamp = int(time.time() * 1000)
                random_suffix = random.randint(1000, 9999)
                new_template_path = f"template_{timestamp}_{random_suffix}.png"

                try:
                    shutil.copy2(template_path, new_template_path)
                    template_path = new_template_path

                    self.template_image = cv2.imread(template_path)
                except Exception as e:
                    messagebox.showerror("错误", f"保存模板图片失败: {e}")
                    return

            threshold = float(self.threshold_entry.get())
            max_retries = int(self.retry_entry.get())
            retry_interval = float(self.retry_interval_entry.get())
            deviation = int(self.deviation_entry.get())
            duration = float(self.duration_entry.get())
            relative = self.relative_var.get()
            ref_mode = self.ref_mode_var.get()
            fixed_x = int(self.fixed_x_entry.get())
            fixed_y = int(self.fixed_y_entry.get())
            scale_x = float(self.scale_x_entry.get())
            scale_y = float(self.scale_y_entry.get())
            screenshot_mode = self.screenshot_mode.get()

            region_coords = None
            coord_left = 0
            coord_top = 0
            coord_right = 1920
            coord_bottom = 1080

            if screenshot_mode == "region":
                region_coords = self.region_coords
            elif screenshot_mode == "coordinates":
                coord_left = int(self.coord_left.get())
                coord_top = int(self.coord_top.get())
                coord_right = int(self.coord_right.get())
                coord_bottom = int(self.coord_bottom.get())

            self.result = {
                "template_path": template_path,
                "threshold": threshold,
                "max_retries": max_retries,
                "retry_interval": retry_interval,
                "deviation": deviation,
                "duration": duration,
                "relative": relative,
                "ref_mode": ref_mode,
                "fixed_x": fixed_x,
                "fixed_y": fixed_y,
                "scale_x": scale_x,
                "scale_y": scale_y,
                "screenshot_mode": screenshot_mode,
                "region_coords": region_coords,
                "coord_left": coord_left,
                "coord_top": coord_top,
                "coord_right": coord_right,
                "coord_bottom": coord_bottom,
                "template_image": self.template_image
            }

            self._is_destroyed = True
            self.destroy()
        except ValueError as e:
            messagebox.showerror("错误", f"请输入有效的数值: {e}")
        except Exception as e:
            messagebox.showerror("错误", f"保存设置时出错: {e}")

    def cancel(self):
        self.is_testing = False
        self._is_destroyed = True

        if hasattr(self, 'temp_screenshot_file') and self.temp_screenshot_file:
            if os.path.exists(self.temp_screenshot_file):
                try:
                    os.remove(self.temp_screenshot_file)
                except:
                    pass

        self.result = None
        self.destroy()

    def destroy(self):
        self._is_destroyed = True
        self.is_testing = False

        if hasattr(self, 'temp_screenshot_file') and self.temp_screenshot_file:
            if os.path.exists(self.temp_screenshot_file):
                try:
                    os.remove(self.temp_screenshot_file)
                except:
                    pass

        super().destroy()

    def show(self):
        self.wait_window()
        return self.result


class MultiActionDialog(tk.Toplevel):
    def __init__(self, parent, relative_mode=False):
        super().__init__(parent)
        self.title("多条指令设置")
        self.geometry("350x300")
        self.parent = parent
        self.result = None
        self.relative_mode = relative_mode

        input_frame = ttk.Frame(self)
        input_frame.pack(pady=20, padx=20, fill=tk.BOTH, expand=True)

        ttk.Label(input_frame, text="指令类型:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.action_type = tk.StringVar(value="move")
        type_frame = ttk.Frame(input_frame)
        type_frame.grid(row=0, column=1, columnspan=2, sticky=tk.W, pady=5)

        ttk.Radiobutton(type_frame, text="移动", variable=self.action_type,
                        value="move").pack(side=tk.LEFT, padx=2)
        ttk.Radiobutton(type_frame, text="左键点击", variable=self.action_type,
                        value="left_click").pack(side=tk.LEFT, padx=2)
        ttk.Radiobutton(type_frame, text="右键点击", variable=self.action_type,
                        value="right_click").pack(side=tk.LEFT, padx=2)

        if relative_mode:
            ttk.Label(input_frame, text="X偏移量(像素):").grid(row=1, column=0, sticky=tk.W, pady=5)
        else:
            ttk.Label(input_frame, text="X坐标(像素):").grid(row=1, column=0, sticky=tk.W, pady=5)

        self.x_offset_entry = ttk.Entry(input_frame, width=15)
        self.x_offset_entry.grid(row=1, column=1, sticky=tk.W, pady=5)
        self.x_offset_entry.insert(0, "0")

        if relative_mode:
            ttk.Label(input_frame, text="Y偏移量(像素):").grid(row=2, column=0, sticky=tk.W, pady=5)
        else:
            ttk.Label(input_frame, text="Y坐标(像素):").grid(row=2, column=0, sticky=tk.W, pady=5)

        self.y_offset_entry = ttk.Entry(input_frame, width=15)
        self.y_offset_entry.grid(row=2, column=1, sticky=tk.W, pady=5)
        self.y_offset_entry.insert(0, "0")

        ttk.Label(input_frame, text="指令数量:").grid(row=3, column=0, sticky=tk.W, pady=5)
        self.count_entry = ttk.Entry(input_frame, width=15)
        self.count_entry.grid(row=3, column=1, sticky=tk.W, pady=5)
        self.count_entry.insert(0, "5")

        ttk.Label(input_frame, text="移动模式:").grid(row=4, column=0, sticky=tk.W, pady=5)
        mode_label = ttk.Label(input_frame, text="相对移动" if relative_mode else "绝对移动")
        mode_label.grid(row=4, column=1, sticky=tk.W, pady=5)

        button_frame = ttk.Frame(self)
        button_frame.pack(pady=10)
        ttk.Button(button_frame, text="确定", command=self.ok).pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="取消", command=self.cancel).pack(side=tk.LEFT, padx=5)

        self.transient(parent)
        self.grab_set()
        self.center_window()

    def center_window(self):
        self.update_idletasks()
        width = self.winfo_width()
        height = self.winfo_height()
        x = (self.winfo_screenwidth() // 2) - (width // 2)
        y = (self.winfo_screenheight() // 2) - (height // 2)
        self.geometry(f'{width}x{height}+{x}+{y}')

    def ok(self):
        try:
            action_type = self.action_type.get()
            x_offset = int(self.x_offset_entry.get())
            y_offset = int(self.y_offset_entry.get())
            count = int(self.count_entry.get())

            if count <= 0:
                messagebox.showerror("错误", "数量必须大于0")
                return

            self.result = (action_type, x_offset, y_offset, count, self.relative_mode)
            self.destroy()
        except ValueError:
            messagebox.showerror("错误", "请输入有效的整数")

    def cancel(self):
        self.result = None
        self.destroy()

    def show(self):
        self.wait_window()
        return self.result


class KeyboardInputDialog(tk.Toplevel):
    def __init__(self, parent):
        super().__init__(parent)
        self.title("键盘输入设置")
        self.geometry("400x350")
        self.parent = parent
        self.result = None
        input_frame = ttk.Frame(self)
        input_frame.pack(pady=20, padx=20, fill=tk.BOTH, expand=True)
        ttk.Label(input_frame, text="输入文本:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.text_entry = tk.Text(input_frame, width=30, height=5)
        self.text_entry.grid(row=0, column=1, sticky=tk.W, pady=5)
        ttk.Label(input_frame, text="输入方式:").grid(row=1, column=0, sticky=tk.W, pady=5)
        self.input_method_var = tk.StringVar(value="自动检测")
        input_method_combo = ttk.Combobox(input_frame, textvariable=self.input_method_var,
                                          values=["自动检测", "直接输入", "剪贴板粘贴"], state="readonly")
        input_method_combo.grid(row=1, column=1, sticky=tk.W, pady=5)
        ttk.Label(input_frame, text="特殊按键:").grid(row=2, column=0, sticky=tk.W, pady=5)
        self.special_key_var = tk.StringVar(value="无")
        special_keys = ["无", "enter", "tab", "space", "backspace", "esc", "up", "down", "left", "right"]
        special_key_combo = ttk.Combobox(input_frame, textvariable=self.special_key_var, values=special_keys,
                                         state="readonly")
        special_key_combo.grid(row=2, column=1, sticky=tk.W, pady=5)
        ttk.Label(input_frame, text="热键组合:").grid(row=3, column=0, sticky=tk.W, pady=5)
        hotkey_frame = ttk.Frame(input_frame)
        hotkey_frame.grid(row=3, column=1, sticky=tk.W, pady=5)
        self.ctrl_var = tk.BooleanVar()
        self.alt_var = tk.BooleanVar()
        self.shift_var = tk.BooleanVar()
        ttk.Checkbutton(hotkey_frame, text="Ctrl", variable=self.ctrl_var).pack(side=tk.LEFT)
        ttk.Checkbutton(hotkey_frame, text="Alt", variable=self.alt_var).pack(side=tk.LEFT)
        ttk.Checkbutton(hotkey_frame, text="Shift", variable=self.shift_var).pack(side=tk.LEFT)
        ttk.Label(hotkey_frame, text="+").pack(side=tk.LEFT)
        self.hotkey_var = tk.StringVar()
        hotkey_combo = ttk.Combobox(hotkey_frame, textvariable=self.hotkey_var, width=5)
        hotkey_combo['values'] = ["无", "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m",
                                  "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z", "Tab",
                                  "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12"]
        hotkey_combo.set("无")
        hotkey_combo.pack(side=tk.LEFT)
        ttk.Label(input_frame, text="输入间隔(秒):").grid(row=4, column=0, sticky=tk.W, pady=5)
        self.interval_entry = ttk.Entry(input_frame, width=15)
        self.interval_entry.grid(row=4, column=1, sticky=tk.W, pady=5)
        self.interval_entry.insert(0, "0.1")
        button_frame = ttk.Frame(self)
        button_frame.pack(pady=10)
        ttk.Button(button_frame, text="确定", command=self.ok).pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="取消", command=self.cancel).pack(side=tk.LEFT, padx=5)
        self.transient(parent)
        self.grab_set()
        self.center_window()

    def center_window(self):
        self.update_idletasks()
        width = self.winfo_width()
        height = self.winfo_height()
        x = (self.winfo_screenwidth() // 2) - (width // 2)
        y = (self.winfo_screenheight() // 2) - (height // 2)
        self.geometry(f'{width}x{height}+{x}+{y}')

    def contains_chinese(self, text):
        return bool(re.search('[\u4e00-\u9fff]', text))

    def ok(self):
        try:
            text = self.text_entry.get("1.0", tk.END).strip()
            input_method = self.input_method_var.get()
            special_key = self.special_key_var.get()
            interval = float(self.interval_entry.get())
            if input_method == "自动检测":
                if self.contains_chinese(text):
                    input_method = "剪贴板粘贴"
                else:
                    input_method = "直接输入"
            hotkey_parts = []
            if self.ctrl_var.get():
                hotkey_parts.append("ctrl")
            if self.alt_var.get():
                hotkey_parts.append("alt")
            if self.shift_var.get():
                hotkey_parts.append("shift")
            hotkey = self.hotkey_var.get()
            if hotkey != "无":
                hotkey_parts.append(hotkey)
            hotkey_combination = "+".join(hotkey_parts) if hotkey_parts else "无"
            self.result = {
                "text": text,
                "input_method": input_method,
                "special_key": special_key,
                "hotkey": hotkey_combination,
                "interval": interval
            }
            self.destroy()
        except ValueError:
            messagebox.showerror("错误", "请输入有效的数字")

    def cancel(self):
        self.result = None
        self.destroy()

    def show(self):
        self.wait_window()
        return self.result


class KeyPressDialog(tk.Toplevel):
    def __init__(self, parent, action_type="按下"):
        super().__init__(parent)
        self.title(f"按键{action_type}设置")
        self.geometry("300x200")
        self.parent = parent
        self.result = None
        self.action_type = action_type

        input_frame = ttk.Frame(self)
        input_frame.pack(pady=20, padx=20, fill=tk.BOTH, expand=True)

        ttk.Label(input_frame, text="按键名称:").grid(row=0, column=0, sticky=tk.W, pady=5)
        self.key_var = tk.StringVar(value="")

        key_combo = ttk.Combobox(
            input_frame,
            textvariable=self.key_var,
            width=10,
            values=["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m",
                    "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z",
                    "0", "1", "2", "3", "4", "5", "6", "7", "8", "9",
                    "space", "enter", "tab", "esc", "backspace", "delete",
                    "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12",
                    "up", "down", "left", "right", "ctrl", "alt", "shift", "win", "cmd"]
        )
        key_combo.grid(row=0, column=1, sticky=tk.W, pady=5)

        button_frame = ttk.Frame(self)
        button_frame.pack(pady=10)

        ttk.Button(button_frame, text="确定", command=self.ok).pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="取消", command=self.cancel).pack(side=tk.LEFT, padx=5)

        self.transient(parent)
        self.grab_set()
        self.center_window()

    def center_window(self):
        self.update_idletasks()
        width = self.winfo_width()
        height = self.winfo_height()
        x = (self.winfo_screenwidth() // 2) - (width // 2)
        y = (self.winfo_screenheight() // 2) - (height // 2)
        self.geometry(f'{width}x{height}+{x}+{y}')

    def ok(self):
        key = self.key_var.get().strip()
        if not key:
            messagebox.showerror("错误", "请输入按键名称")
            return

        self.result = {
            "type": self.action_type,
            "key": key
        }
        self.destroy()

    def cancel(self):
        self.result = None
        self.destroy()

    def show(self):
        self.wait_window()
        return self.result


class AutomationTool:
    def __init__(self, root):
        self.root = root
        self.root.title("SimuTouch")
        self.root.geometry("700x900")

        self.monitoring = False
        self.locked_coords = (0, 0)
        self.actions = []
        self.stop_key = "f2"
        self.deviation = 0
        self.move_duration = 0
        self.relative_mode = False
        self.is_running = False
        self.current_action_index = 0

        self.drag_data = {"item": None, "index": None, "y": 0}
        self.status_label = None
        self.create_interface()
        self.start_mouse_monitoring()

    def create_interface(self):
        main_frame = ttk.Frame(self.root)
        main_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)

        canvas = tk.Canvas(main_frame)
        v_scrollbar = ttk.Scrollbar(main_frame, orient=tk.VERTICAL, command=canvas.yview)
        h_scrollbar = ttk.Scrollbar(main_frame, orient=tk.HORIZONTAL, command=canvas.xview)

        v_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        h_scrollbar.pack(side=tk.BOTTOM, fill=tk.X)
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

        canvas.configure(yscrollcommand=v_scrollbar.set, xscrollcommand=h_scrollbar.set)

        scrollable_frame = ttk.Frame(canvas)
        canvas.create_window((0, 0), window=scrollable_frame, anchor="nw")

        def configure_scroll_region(event):
            canvas.configure(scrollregion=canvas.bbox("all"))

        scrollable_frame.bind("<Configure>", configure_scroll_region)

        coord_frame = ttk.LabelFrame(scrollable_frame, text="鼠标坐标监控", padding="5")
        coord_frame.grid(row=0, column=0, columnspan=3, sticky=(tk.W, tk.E), pady=5)

        self.coord_label = ttk.Label(coord_frame, text="实时坐标: X: - , Y: -")
        self.coord_label.grid(row=0, column=0, columnspan=2, sticky=tk.W)

        ttk.Label(coord_frame, text="停止按键:").grid(row=1, column=0, sticky=tk.W)
        self.stop_key_entry = ttk.Entry(coord_frame, width=20)
        self.stop_key_entry.insert(0, self.stop_key)
        self.stop_key_entry.grid(row=1, column=1, sticky=tk.W, padx=5)

        ttk.Label(coord_frame, text="锁定坐标:").grid(row=2, column=0, sticky=tk.W)
        self.locked_coord_entry = ttk.Entry(coord_frame, width=20)
        self.locked_coord_entry.grid(row=2, column=1, sticky=tk.W, padx=5)

        ttk.Button(coord_frame, text="更新停止键", command=self.update_stop_key).grid(row=1, column=2, padx=5)

        settings_frame = ttk.LabelFrame(scrollable_frame, text="设置", padding="5")
        settings_frame.grid(row=1, column=0, columnspan=3, sticky=(tk.W, tk.E), pady=5)

        ttk.Label(settings_frame, text="最大偏差(像素):").grid(row=0, column=0, sticky=tk.W)
        self.deviation_entry = ttk.Entry(settings_frame, width=10)
        self.deviation_entry.insert(0, "0")
        self.deviation_entry.grid(row=0, column=1, sticky=tk.W, padx=5)

        ttk.Label(settings_frame, text="移动时间(秒):").grid(row=0, column=2, sticky=tk.W)
        self.duration_entry = ttk.Entry(settings_frame, width=10)
        self.duration_entry.insert(0, "0")
        self.duration_entry.grid(row=0, column=3, sticky=tk.W, padx=5)

        ttk.Label(settings_frame, text="相对移动:").grid(row=0, column=4, sticky=tk.W)
        self.relative_mode_var = tk.BooleanVar(value=False)
        self.relative_mode_check = ttk.Checkbutton(settings_frame, variable=self.relative_mode_var)
        self.relative_mode_check.grid(row=0, column=5, sticky=tk.W, padx=5)

        ttk.Button(settings_frame, text="更新设置", command=self.update_settings).grid(row=0, column=6, padx=5)

        action_frame = ttk.LabelFrame(scrollable_frame, text="添加动作", padding="5")
        action_frame.grid(row=2, column=0, columnspan=3, sticky=(tk.W, tk.E), pady=5)

        ttk.Button(action_frame, text="移动鼠标", command=self.add_move_action).grid(row=0, column=0, padx=2)
        ttk.Button(action_frame, text="左键点击", command=self.add_left_click_action).grid(row=0, column=1, padx=2)
        ttk.Button(action_frame, text="右键点击", command=self.add_right_click_action).grid(row=0, column=2, padx=2)
        ttk.Button(action_frame, text="左键按下", command=self.add_left_down_action).grid(row=0, column=3, padx=2)
        ttk.Button(action_frame, text="左键抬起", command=self.add_left_up_action).grid(row=0, column=4, padx=2)
        ttk.Button(action_frame, text="右键按下", command=self.add_right_down_action).grid(row=1, column=0, padx=2)
        ttk.Button(action_frame, text="右键抬起", command=self.add_right_up_action).grid(row=1, column=1, padx=2)
        ttk.Button(action_frame, text="多条指令", command=self.add_multiple_actions).grid(row=1, column=2, padx=2)
        ttk.Button(action_frame, text="键盘输入", command=self.add_keyboard_input_action).grid(row=1, column=3, padx=2)
        ttk.Button(action_frame, text="延时等待", command=self.add_delay_action).grid(row=1, column=4, padx=2)
        ttk.Button(action_frame, text="图片识别", command=self.add_image_recognition_action).grid(row=2, column=0,
                                                                                                  padx=2)
        ttk.Button(action_frame, text="按键按下", command=self.add_key_down_action).grid(row=2, column=1, padx=2)
        ttk.Button(action_frame, text="按键抬起", command=self.add_key_up_action).grid(row=2, column=2, padx=2)

        list_frame = ttk.LabelFrame(scrollable_frame, text="动作列表", padding="5")
        list_frame.grid(row=3, column=0, columnspan=3, sticky=(tk.W, tk.E, tk.N, tk.S), pady=5)

        columns = ("序号", "类型", "参数", "坐标/详情")
        self.action_tree = ttk.Treeview(list_frame, columns=columns, show="headings", height=15)

        for col in columns:
            self.action_tree.heading(col, text=col)
            if col == "序号":
                self.action_tree.column(col, width=50)
            elif col == "类型":
                self.action_tree.column(col, width=100)
            elif col == "参数":
                self.action_tree.column(col, width=150)
            else:
                self.action_tree.column(col, width=300)

        self.action_tree.grid(row=0, column=0, columnspan=2, sticky=(tk.W, tk.E, tk.N, tk.S))

        tree_v_scrollbar = ttk.Scrollbar(list_frame, orient=tk.VERTICAL, command=self.action_tree.yview)
        tree_v_scrollbar.grid(row=0, column=2, sticky=tk.NS)
        self.action_tree.configure(yscrollcommand=tree_v_scrollbar.set)

        tree_h_scrollbar = ttk.Scrollbar(list_frame, orient=tk.HORIZONTAL, command=self.action_tree.xview)
        tree_h_scrollbar.grid(row=1, column=0, columnspan=2, sticky=tk.EW)
        self.action_tree.configure(xscrollcommand=tree_h_scrollbar.set)

        self.action_tree.bind("<Double-1>", self.on_action_double_click)
        self.action_tree.bind("<ButtonPress-1>", self.on_drag_start)
        self.action_tree.bind("<B1-Motion>", self.on_drag_motion)
        self.action_tree.bind("<ButtonRelease-1>", self.on_drag_release)

        control_frame = ttk.Frame(scrollable_frame)
        control_frame.grid(row=4, column=0, columnspan=3, pady=10)

        ttk.Button(control_frame, text="运行", command=self.run_actions).grid(row=0, column=0, padx=5)
        ttk.Button(control_frame, text="清空", command=self.clear_actions).grid(row=0, column=3, padx=5)
        ttk.Button(control_frame, text="删除选中", command=self.delete_selected).grid(row=0, column=4, padx=5)
        ttk.Button(control_frame, text="导出指令", command=self.export_actions).grid(row=0, column=5, padx=5)
        ttk.Button(control_frame, text="导入指令", command=self.import_actions).grid(row=0, column=6, padx=5)

        scrollable_frame.columnconfigure(0, weight=1)
        scrollable_frame.rowconfigure(3, weight=1)
        list_frame.columnconfigure(0, weight=1)
        list_frame.rowconfigure(0, weight=1)

        self.stop_key_entry.bind("<FocusOut>", lambda e: self.update_stop_key())
        self.locked_coord_entry.bind("<FocusOut>", lambda e: self.update_locked_coord())
        self.relative_mode_var.trace("w", lambda *args: self.update_relative_mode())

    def update_relative_mode(self):
        self.relative_mode = self.relative_mode_var.get()

    def add_key_down_action(self):
        dialog = KeyPressDialog(self.root, action_type="按键按下")
        result = dialog.show()

        if result is None:
            return

        self.actions.append({
            "type": "key_down",
            "key": result["key"]
        })
        self.update_action_list()

    def add_key_up_action(self):
        dialog = KeyPressDialog(self.root, action_type="按键抬起")
        result = dialog.show()

        if result is None:
            return

        self.actions.append({
            "type": "key_up",
            "key": result["key"]
        })
        self.update_action_list()

    def add_image_recognition_action(self):
        dialog = ImageRecognitionDialog(self.root)
        result = dialog.show()
        if result is None:
            return

        self.actions.append({
            "type": "image_recognition",
            "template_path": result["template_path"],
            "threshold": result["threshold"],
            "max_retries": result["max_retries"],
            "retry_interval": result["retry_interval"],
            "deviation": result["deviation"],
            "duration": result["duration"],
            "relative": result["relative"],
            "ref_mode": result["ref_mode"],
            "fixed_x": result["fixed_x"],
            "fixed_y": result["fixed_y"],
            "scale_x": result["scale_x"],
            "scale_y": result["scale_y"],
            "screenshot_mode": result["screenshot_mode"],
            "region_coords": result["region_coords"],
            "coord_left": result["coord_left"],
            "coord_top": result["coord_top"],
            "coord_right": result["coord_right"],
            "coord_bottom": result["coord_bottom"],
            "template_image": result["template_image"]
        })
        self.update_action_list()

    def on_drag_start(self, event):
        item = self.action_tree.identify_row(event.y)
        if item:
            self.drag_data["item"] = item
            self.drag_data["index"] = self.action_tree.index(item)
            self.drag_data["y"] = event.y
        else:
            self.drag_data["item"] = None
            self.drag_data["index"] = None

    def on_drag_motion(self, event):
        if not self.drag_data["item"]:
            return
        delta_y = event.y - self.drag_data["y"]
        self.drag_data["y"] = event.y

    def on_drag_release(self, event):
        if not self.drag_data["item"]:
            return
        target_item = self.action_tree.identify_row(event.y)
        if target_item and self.drag_data["item"] != target_item:
            target_index = self.action_tree.index(target_item)
            drag_index = self.drag_data["index"]
            dragged_action = self.actions.pop(drag_index)
            if target_index > drag_index:
                new_index = target_index
            else:
                new_index = target_index
            self.actions.insert(new_index, dragged_action)
            self.update_action_list()
            children = self.action_tree.get_children()
            if new_index < len(children):
                self.action_tree.selection_set(children[new_index])
        self.drag_data = {"item": None, "index": None, "y": 0}

    def add_delay_action(self):
        delay = simpledialog.askfloat("延时设置", "请输入延时时间(秒):",
                                      initialvalue=1.0, minvalue=0.1, parent=self.root)
        if delay is not None:
            self.actions.append({
                "type": "delay",
                "duration": delay
            })
            self.update_action_list()

    def add_keyboard_input_action(self):
        dialog = KeyboardInputDialog(self.root)
        result = dialog.show()
        if result is None:
            return
        self.actions.append({
            "type": "keyboard_input",
            "text": result["text"],
            "input_method": result["input_method"],
            "special_key": result["special_key"],
            "hotkey": result["hotkey"],
            "interval": result["interval"]
        })
        self.update_action_list()

    def add_multiple_actions(self):
        if not self.locked_coords or self.locked_coords == (0, 0):
            messagebox.showwarning("警告", "请先锁定坐标")
            return

        dialog = MultiActionDialog(self.root, self.relative_mode)
        result = dialog.show()

        if result is None:
            return

        action_type, x_offset, y_offset, count, relative_mode = result

        if relative_mode:
            for i in range(count):
                action_data = {
                    "type": action_type,
                    "x": x_offset,
                    "y": y_offset,
                    "duration": self.move_duration,
                    "deviation": self.deviation,
                    "relative": relative_mode
                }
                self.actions.append(action_data)
        else:
            current_x, current_y = self.locked_coords
            for i in range(count):
                target_x = current_x + (i + 1) * x_offset
                target_y = current_y + (i + 1) * y_offset

                action_data = {
                    "type": action_type,
                    "x": target_x,
                    "y": target_y,
                    "duration": self.move_duration,
                    "deviation": self.deviation,
                    "relative": relative_mode
                }
                self.actions.append(action_data)

        self.update_action_list()

    def start_mouse_monitoring(self):
        self.monitoring = True
        self.monitor_thread = threading.Thread(target=self.monitor_mouse, daemon=True)
        self.monitor_thread.start()

    def monitor_mouse(self):
        while self.monitoring:
            try:
                x, y = get_cursor_pos()
                self.coord_label.config(text=f"实时坐标: X: {x}, Y: {y}")

                if is_combo_pressed(self.stop_key):
                    self.locked_coords = (x, y)
                    self.locked_coord_entry.delete(0, tk.END)
                    self.locked_coord_entry.insert(0, f"{x}, {y}")
                    time.sleep(0.5)

            except Exception as e:
                pass
            time.sleep(0.01)

    def update_stop_key(self):
        new_key = self.stop_key_entry.get().strip().lower()
        if not new_key:
            return

        if '+' in new_key:
            keys = new_key.split('+')
            valid = True
            for key in keys:
                key = key.strip()
                if key not in VK_CODES and len(key) > 1:
                    if not (key.startswith('f') and key[1:].isdigit() and 1 <= int(key[1:]) <= 12):
                        valid = False
                        break
            if valid:
                self.stop_key = new_key
                messagebox.showinfo("提示", f"停止键已更新为: {new_key}")
            else:
                messagebox.showerror("错误", f"无效的组合键格式: {new_key}\n支持格式: ctrl+y, alt+e, f1, f2等")
        else:
            if new_key in VK_CODES:
                self.stop_key = new_key
            else:
                self.stop_key = new_key[0] if new_key else 'f2'
            messagebox.showinfo("提示", f"停止键已更新为: {self.stop_key}")

    def update_settings(self):
        try:
            self.deviation = int(self.deviation_entry.get())
            self.move_duration = float(self.duration_entry.get())
            self.relative_mode = self.relative_mode_var.get()
            messagebox.showinfo("成功",
                                f"设置已更新: 偏差={self.deviation}px, 移动时间={self.move_duration}秒, 相对移动={self.relative_mode}")
        except ValueError:
            messagebox.showerror("错误", "请输入有效的数字")

    def update_locked_coord(self):
        try:
            coord_str = self.locked_coord_entry.get().strip()
            if coord_str:
                x, y = map(int, coord_str.split(','))
                self.locked_coords = (x, y)
        except ValueError:
            messagebox.showerror("错误", "坐标格式错误，请使用 'x, y' 格式")

    def add_move_action(self):
        if not self.locked_coords or self.locked_coords == (0, 0):
            messagebox.showwarning("警告", "请先锁定坐标")
            return

        if self.relative_mode:
            dialog = tk.Toplevel(self.root)
            dialog.title("相对移动设置")
            dialog.geometry("300x150")
            dialog.transient(self.root)
            dialog.grab_set()

            dialog.update_idletasks()
            x = (self.root.winfo_screenwidth() // 2) - (150)
            y = (self.root.winfo_screenheight() // 2) - (75)
            dialog.geometry(f"+{x}+{y}")

            ttk.Label(dialog, text="X轴偏移量(像素):").grid(row=0, column=0, padx=10, pady=10, sticky=tk.W)
            x_entry = ttk.Entry(dialog, width=10)
            x_entry.grid(row=0, column=1, padx=10, pady=10)
            x_entry.insert(0, "10")

            ttk.Label(dialog, text="Y轴偏移量(像素):").grid(row=1, column=0, padx=10, pady=10, sticky=tk.W)
            y_entry = ttk.Entry(dialog, width=10)
            y_entry.grid(row=1, column=1, padx=10, pady=10)
            y_entry.insert(0, "0")

            result = [None, None]

            def on_ok():
                try:
                    x_val = int(x_entry.get())
                    y_val = int(y_entry.get())
                    result[0] = x_val
                    result[1] = y_val
                    dialog.destroy()
                except ValueError:
                    messagebox.showerror("错误", "请输入有效的整数")

            def on_cancel():
                dialog.destroy()

            button_frame = ttk.Frame(dialog)
            button_frame.grid(row=2, column=0, columnspan=2, pady=10)

            ttk.Button(button_frame, text="确定", command=on_ok).pack(side=tk.LEFT, padx=5)
            ttk.Button(button_frame, text="取消", command=on_cancel).pack(side=tk.LEFT, padx=5)

            self.root.wait_window(dialog)

            x, y = result[0], result[1]

            if x is None or y is None:
                return
        else:
            x = self.locked_coords[0]
            y = self.locked_coords[1]

        if x is not None and y is not None:
            self.actions.append({
                "type": "move",
                "x": x,
                "y": y,
                "duration": self.move_duration,
                "deviation": self.deviation,
                "relative": self.relative_mode
            })
            self.update_action_list()

    def add_left_click_action(self):
        if not self.locked_coords or self.locked_coords == (0, 0):
            messagebox.showwarning("警告", "请先锁定坐标")
            return
        if self.relative_mode:
            x = self.locked_coords[0]
            y = self.locked_coords[1]
        else:
            x = self.locked_coords[0]
            y = self.locked_coords[1]
        self.actions.append({
            "type": "left_click",
            "x": x,
            "y": y,
            "duration": self.move_duration,
            "deviation": self.deviation,
            "relative": self.relative_mode
        })
        self.update_action_list()

    def add_right_click_action(self):
        if not self.locked_coords or self.locked_coords == (0, 0):
            messagebox.showwarning("警告", "请先锁定坐标")
            return
        if self.relative_mode:
            x = self.locked_coords[0]
            y = self.locked_coords[1]
        else:
            x = self.locked_coords[0]
            y = self.locked_coords[1]
        self.actions.append({
            "type": "right_click",
            "x": x,
            "y": y,
            "duration": self.move_duration,
            "deviation": self.deviation,
            "relative": self.relative_mode
        })
        self.update_action_list()

    def add_left_down_action(self):
        self.actions.append({"type": "left_down"})
        self.update_action_list()

    def add_left_up_action(self):
        self.actions.append({"type": "left_up"})
        self.update_action_list()

    def add_right_down_action(self):
        self.actions.append({"type": "right_down"})
        self.update_action_list()

    def add_right_up_action(self):
        self.actions.append({"type": "right_up"})
        self.update_action_list()

    def update_action_list(self):
        for item in self.action_tree.get_children():
            self.action_tree.delete(item)
        for i, action in enumerate(self.actions, 1):
            action_type = action["type"]
            if action_type == "move":
                relative = action.get("relative", False)
                if relative:
                    params = f"相对移动"
                    details = f"偏移:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
                else:
                    params = f"绝对移动"
                    details = f"坐标:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
            elif action_type == "left_click":
                relative = action.get("relative", False)
                if relative:
                    params = f"左键点击(相对)"
                    details = f"偏移:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
                else:
                    params = f"左键点击(绝对)"
                    details = f"坐标:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
            elif action_type == "right_click":
                relative = action.get("relative", False)
                if relative:
                    params = f"右键点击(相对)"
                    details = f"偏移:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
                else:
                    params = f"右键点击(绝对)"
                    details = f"坐标:({action['x']}, {action['y']}) 偏差:{action['deviation']}px 时间:{action['duration']}s"
            elif action_type == "left_down":
                params = "左键按下"
                details = "立即执行"
            elif action_type == "left_up":
                params = "左键抬起"
                details = "立即执行"
            elif action_type == "right_down":
                params = "右键按下"
                details = "立即执行"
            elif action_type == "right_up":
                params = "右键抬起"
                details = "立即执行"
            elif action_type == "keyboard_input":
                params = f"键盘输入"
                details_parts = []
                text_preview = action["text"][:20] + "..." if len(action["text"]) > 20 else action["text"]
                if action["text"]:
                    details_parts.append(f"文本:'{text_preview}'")
                if action["special_key"] != "无":
                    details_parts.append(f"按键:{action['special_key']}")
                if action["hotkey"] != "无":
                    details_parts.append(f"热键:{action['hotkey']}")
                details_parts.append(f"方式:{action['input_method']}")
                details_parts.append(f"间隔:{action['interval']}s")
                details = " ".join(details_parts)
            elif action_type == "delay":
                params = f"延时等待"
                details = f"{action['duration']}秒"
            elif action_type == "image_recognition":
                params = f"图片识别"
                details_parts = []

                screenshot_mode = action.get("screenshot_mode", "fullscreen")
                if screenshot_mode == "fullscreen":
                    details_parts.append("截图:全屏")
                elif screenshot_mode == "region":
                    if action.get("region_coords"):
                        x1, y1, x2, y2 = action["region_coords"]
                        details_parts.append(f"截图:区域({x1},{y1}-{x2},{y2})")
                    else:
                        details_parts.append("截图:区域")
                elif screenshot_mode == "coordinates":
                    left = action.get("coord_left", 0)
                    top = action.get("coord_top", 0)
                    right = action.get("coord_right", 1920)
                    bottom = action.get("coord_bottom", 1080)
                    details_parts.append(f"截图:坐标({left},{top}-{right},{bottom})")

                relative = action.get("relative", False)
                if relative:
                    details_parts.append("模式:相对")
                    ref_mode = action.get("ref_mode", "current")
                    if ref_mode == "fixed":
                        details_parts.append("参考点:固定")
                        details_parts.append(f"坐标:({action.get('fixed_x', 960)},{action.get('fixed_y', 540)})")
                    else:
                        details_parts.append("参考点:当前鼠标")
                    details_parts.append(f"倍率:({action.get('scale_x', 1.0)},{action.get('scale_y', 1.0)})")
                else:
                    details_parts.append("模式:绝对")

                details_parts.extend([
                    f"阈值:{action['threshold']}",
                    f"偏差:{action['deviation']}px",
                    f"时间:{action['duration']}s"
                ])
                if action["max_retries"] == 0:
                    details_parts.append("重试:无限")
                else:
                    details_parts.append(f"重试:{action['max_retries']}次")
                details_parts.append(f"间隔:{action['retry_interval']}秒")
                details = " | ".join(details_parts)
            elif action_type == "key_down":
                params = f"按键按下"
                details = f"按键: {action.get('key', '未知')}"
            elif action_type == "key_up":
                params = f"按键抬起"
                details = f"按键: {action.get('key', '未知')}"
            else:
                params = "未知动作"
                details = ""
            self.action_tree.insert("", "end", values=(i, action_type, params, details))

    def on_action_double_click(self, event):
        selected_item = self.action_tree.selection()
        if not selected_item:
            return
        item = selected_item[0]
        index = self.action_tree.index(item)
        if 0 <= index < len(self.actions):
            self.edit_action(index)

    def edit_action(self, index):
        action = self.actions[index]
        if action["type"] == "image_recognition":
            dialog = ImageRecognitionDialog(self.root)

            if dialog.template_path_entry:
                dialog.template_path_entry.delete(0, tk.END)
                template_path = action.get("template_path", "")
                dialog.template_path_entry.insert(0, template_path)

            if action.get("template_image") is not None:
                dialog.template_image = action["template_image"]
                if template_path and os.path.exists(template_path):
                    try:
                        dialog.show_image_preview(template_path)
                    except:
                        pass

            if dialog.threshold_entry:
                dialog.threshold_entry.delete(0, tk.END)
                dialog.threshold_entry.insert(0, str(action.get("threshold", 0.8)))

            if dialog.retry_entry:
                dialog.retry_entry.delete(0, tk.END)
                dialog.retry_entry.insert(0, str(action.get("max_retries", 0)))

            if dialog.retry_interval_entry:
                dialog.retry_interval_entry.delete(0, tk.END)
                dialog.retry_interval_entry.insert(0, str(action.get("retry_interval", 1)))

            if dialog.deviation_entry:
                dialog.deviation_entry.delete(0, tk.END)
                dialog.deviation_entry.insert(0, str(action.get("deviation", 0)))

            if dialog.duration_entry:
                dialog.duration_entry.delete(0, tk.END)
                dialog.duration_entry.insert(0, str(action.get("duration", 0)))

            if hasattr(dialog, 'relative_var'):
                dialog.relative_var.set(action.get("relative", False))

            if hasattr(dialog, 'ref_mode_var'):
                dialog.ref_mode_var.set(action.get("ref_mode", "current"))

            if dialog.fixed_x_entry:
                dialog.fixed_x_entry.delete(0, tk.END)
                dialog.fixed_x_entry.insert(0, str(action.get("fixed_x", 960)))

            if dialog.fixed_y_entry:
                dialog.fixed_y_entry.delete(0, tk.END)
                dialog.fixed_y_entry.insert(0, str(action.get("fixed_y", 540)))

            if dialog.scale_x_entry:
                dialog.scale_x_entry.delete(0, tk.END)
                dialog.scale_x_entry.insert(0, str(action.get("scale_x", 1.0)))

            if dialog.scale_y_entry:
                dialog.scale_y_entry.delete(0, tk.END)
                dialog.scale_y_entry.insert(0, str(action.get("scale_y", 1.0)))

            if hasattr(dialog, 'screenshot_mode'):
                screenshot_mode = action.get("screenshot_mode", "fullscreen")
                dialog.screenshot_mode.set(screenshot_mode)

            if screenshot_mode == "region":
                region_coords = action.get("region_coords")
                if region_coords and hasattr(dialog, 'region_label'):
                    dialog.region_coords = region_coords
                    x1, y1, x2, y2 = region_coords
                    dialog.region_label.config(text=f"{x1},{y1}-{x2},{y2}")

            elif screenshot_mode == "coordinates":
                if dialog.coord_left:
                    dialog.coord_left.delete(0, tk.END)
                    dialog.coord_left.insert(0, str(action.get("coord_left", 0)))

                if dialog.coord_top:
                    dialog.coord_top.delete(0, tk.END)
                    dialog.coord_top.insert(0, str(action.get("coord_top", 0)))

                if dialog.coord_right:
                    dialog.coord_right.delete(0, tk.END)
                    dialog.coord_right.insert(0, str(action.get("coord_right", 1920)))

                if dialog.coord_bottom:
                    dialog.coord_bottom.delete(0, tk.END)
                    dialog.coord_bottom.insert(0, str(action.get("coord_bottom", 1080)))

            if hasattr(dialog, 'on_mode_changed'):
                dialog.on_mode_changed()

            if hasattr(dialog, 'on_relative_changed'):
                dialog.on_relative_changed()

            if hasattr(dialog, 'on_ref_mode_changed'):
                dialog.on_ref_mode_changed()

            result = dialog.show()
            if result is not None:
                action.update(result)
                self.update_action_list()
            return

        if action["type"] == "keyboard_input":
            dialog = KeyboardInputDialog(self.root)
            if dialog.text_entry:
                dialog.text_entry.delete("1.0", tk.END)
                dialog.text_entry.insert("1.0", action.get("text", ""))

            if hasattr(dialog, 'input_method_var'):
                dialog.input_method_var.set(action.get("input_method", "自动检测"))

            if hasattr(dialog, 'special_key_var'):
                dialog.special_key_var.set(action.get("special_key", "无"))

            if hasattr(dialog, 'hotkey_var'):
                hotkey = action.get("hotkey", "无")
                if hotkey != "无":
                    parts = hotkey.split('+')
                    if hasattr(dialog, 'ctrl_var'):
                        dialog.ctrl_var.set("ctrl" in parts)
                    if hasattr(dialog, 'alt_var'):
                        dialog.alt_var.set("alt" in parts)
                    if hasattr(dialog, 'shift_var'):
                        dialog.shift_var.set("shift" in parts)

                    for part in reversed(parts):
                        if part not in ["ctrl", "alt", "shift"]:
                            dialog.hotkey_var.set(part)
                            break

            if dialog.interval_entry:
                dialog.interval_entry.delete(0, tk.END)
                dialog.interval_entry.insert(0, str(action.get("interval", 0.1)))

            result = dialog.show()
            if result is not None:
                action.update(result)
                self.update_action_list()
            return

        if action["type"] in ["key_down", "key_up"]:
            dialog = KeyPressDialog(self.root, action_type=action["type"])
            if hasattr(dialog, 'key_var'):
                dialog.key_var.set(action.get("key", ""))

            result = dialog.show()
            if result is not None:
                action.update(result)
                self.update_action_list()
            return

        if action["type"] == "delay":
            new_duration = simpledialog.askfloat("编辑延时", "请输入新的延时时间(秒):",
                                                 initialvalue=action.get("duration", 1.0),
                                                 minvalue=0.1, parent=self.root)
            if new_duration is not None:
                action["duration"] = new_duration
                self.update_action_list()
            return

        edit_window = tk.Toplevel(self.root)
        edit_window.title(f"编辑动作 - 序号 {index + 1}")
        edit_window.geometry("400x350")
        edit_window.transient(self.root)
        edit_window.grab_set()

        ttk.Label(edit_window, text=f"动作类型: {action['type']}").pack(pady=5)

        relative_var = tk.BooleanVar(value=action.get("relative", False))
        relative_frame = ttk.Frame(edit_window)
        relative_frame.pack(pady=5)
        ttk.Checkbutton(relative_frame, text="相对移动", variable=relative_var).pack(side=tk.LEFT)

        x_var = tk.StringVar(value=str(action.get('x', 0)))
        y_var = tk.StringVar(value=str(action.get('y', 0)))
        deviation_var = tk.StringVar(value=str(action.get('deviation', 0)))
        duration_var = tk.StringVar(value=str(action.get('duration', 0)))

        if action["type"] in ["move", "left_click", "right_click"]:
            ttk.Label(edit_window, text="X 坐标/偏移:").pack()
            x_entry = ttk.Entry(edit_window, textvariable=x_var)
            x_entry.pack(pady=2)

            ttk.Label(edit_window, text="Y 坐标/偏移:").pack()
            y_entry = ttk.Entry(edit_window, textvariable=y_var)
            y_entry.pack(pady=2)

        ttk.Label(edit_window, text="偏差 (像素):").pack()
        deviation_entry = ttk.Entry(edit_window, textvariable=deviation_var)
        deviation_entry.pack(pady=2)

        ttk.Label(edit_window, text="移动时间 (秒):").pack()
        duration_entry = ttk.Entry(edit_window, textvariable=duration_var)
        duration_entry.pack(pady=2)

        def save_changes():
            try:
                if action["type"] in ["move", "left_click", "right_click"]:
                    action['x'] = int(x_var.get())
                    action['y'] = int(y_var.get())

                action['deviation'] = int(deviation_var.get())
                action['duration'] = float(duration_var.get())
                action['relative'] = relative_var.get()

                self.update_action_list()
                edit_window.destroy()
            except ValueError as e:
                messagebox.showerror("错误", f"输入值无效: {e}")

        button_frame = ttk.Frame(edit_window)
        button_frame.pack(pady=10)
        ttk.Button(button_frame, text="保存", command=save_changes).pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="取消", command=edit_window.destroy).pack(side=tk.LEFT, padx=5)

    def clear_actions(self):
        if self.actions:
            if messagebox.askyesno("确认", "确定要清空所有动作吗？"):
                self.actions.clear()
                self.update_action_list()

    def delete_selected(self):
        selected = self.action_tree.selection()
        if selected:
            if messagebox.askyesno("确认", "确定要删除选中的动作吗？"):
                for item in reversed(selected):
                    index = self.action_tree.index(item)
                    if 0 <= index < len(self.actions):
                        del self.actions[index]
                self.update_action_list()

    def export_actions(self):
        if not self.actions:
            messagebox.showwarning("警告", "没有可导出的动作")
            return
        file_path = filedialog.asksaveasfilename(
            title="导出动作列表",
            defaultextension=".txt",
            filetypes=[("TXT文件", "*.txt")]
        )
        if file_path:
            try:
                with open(file_path, 'w', encoding='utf-8') as f:
                    f.write("# 自动化工具动作列表导出文件\n")
                    f.write(f"# 导出时间: {time.strftime('%Y-%m-%d %H:%M:%S')}\n")
                    f.write(f"# 动作总数: {len(self.actions)}\n")
                    f.write("# 格式: 类型|参数1|参数2|...\n\n")
                    for i, action in enumerate(self.actions, 1):
                        action_type = action["type"]
                        line = f"{i}. {action_type}"
                        if action_type in ["move", "left_click", "right_click"]:
                            relative = action.get("relative", False)
                            line += f"|relative:{relative}|x:{action['x']}|y:{action['y']}|duration:{action['duration']}|deviation:{action['deviation']}"
                        elif action_type == "keyboard_input":
                            line += f"|text:{action['text']}|input_method:{action['input_method']}|special_key:{action['special_key']}|hotkey:{action['hotkey']}|interval:{action['interval']}"
                        elif action_type == "delay":
                            line += f"|duration:{action['duration']}"
                        elif action_type == "image_recognition":
                            relative = action.get("relative", False)
                            scale_x = action.get("scale_x", 1.0)
                            scale_y = action.get("scale_y", 1.0)
                            ref_mode = action.get("ref_mode", "current")
                            fixed_x = action.get("fixed_x", 960)
                            fixed_y = action.get("fixed_y", 540)
                            screenshot_mode = action.get("screenshot_mode", "fullscreen")
                            line += f"|relative:{relative}|scale_x:{scale_x}|scale_y:{scale_y}|ref_mode:{ref_mode}|fixed_x:{fixed_x}|fixed_y:{fixed_y}|screenshot_mode:{screenshot_mode}"
                            if screenshot_mode == "region" and action.get("region_coords"):
                                x1, y1, x2, y2 = action["region_coords"]
                                line += f"|region_coords:{x1},{y1},{x2},{y2}"
                            elif screenshot_mode == "coordinates":
                                line += f"|coord_left:{action.get('coord_left', 0)}|coord_top:{action.get('coord_top', 0)}|coord_right:{action.get('coord_right', 1920)}|coord_bottom:{action.get('coord_bottom', 1080)}"
                            line += f"|template_path:{action['template_path']}|threshold:{action['threshold']}|max_retries:{action['max_retries']}|retry_interval:{action['retry_interval']}|deviation:{action['deviation']}|duration:{action['duration']}"
                        elif action_type in ["key_down", "key_up"]:
                            line += f"|key:{action.get('key', '')}"
                        f.write(line + "\n")
                messagebox.showinfo("成功", f"动作列表已导出到: {file_path}")
            except Exception as e:
                messagebox.showerror("错误", f"导出失败: {e}")

    def import_actions(self):
        file_path = filedialog.askopenfilename(
            title="导入动作列表",
            filetypes=[("TXT文件", "*.txt")]
        )
        if file_path:
            try:
                imported_actions = []
                with open(file_path, 'r', encoding='utf-8') as f:
                    for line_num, line in enumerate(f, 1):
                        line = line.strip()
                        if not line or line.startswith('#'):
                            continue
                        parts = line.split('|')
                        if not parts:
                            continue
                        action_part = parts[0]
                        if '.' in action_part:
                            action_type = action_part.split('.', 1)[1].strip()
                        else:
                            action_type = action_part.strip()
                        action = {"type": action_type}
                        for part in parts[1:]:
                            if ':' in part:
                                key, value = part.split(':', 1)
                                key = key.strip()
                                value = value.strip()
                                if key in ['x', 'y', 'deviation', 'max_retries', 'fixed_x', 'fixed_y', 'coord_left',
                                           'coord_top', 'coord_right', 'coord_bottom']:
                                    try:
                                        value = int(value)
                                    except ValueError:
                                        value = 0
                                elif key in ['duration', 'interval', 'threshold', 'retry_interval', 'scale_x',
                                             'scale_y']:
                                    try:
                                        value = float(value)
                                    except ValueError:
                                        value = 0.0
                                elif key in ['relative']:
                                    value = value.lower() == 'true'
                                elif key in ['ref_mode', 'screenshot_mode', 'template_path', 'text', 'input_method',
                                             'special_key', 'hotkey']:
                                    value = value
                                elif key == 'region_coords':
                                    coords = value.split(',')
                                    if len(coords) == 4:
                                        value = (int(coords[0]), int(coords[1]), int(coords[2]), int(coords[3]))
                                    else:
                                        value = None
                                action[key] = value
                        if action_type == "image_recognition" and 'template_path' in action:
                            try:
                                template_path = action['template_path']
                                if os.path.exists(template_path):
                                    action['template_image'] = cv2.imread(template_path)
                                else:
                                    messagebox.showwarning("警告", f"第{line_num}行: 模板图片不存在: {template_path}")
                                    action['template_image'] = None
                            except Exception as e:
                                messagebox.showerror("错误", f"第{line_num}行: 加载模板图片失败: {e}")
                                action['template_image'] = None
                        imported_actions.append(action)
                if imported_actions:
                    self.actions.extend(imported_actions)
                    self.update_action_list()
                    messagebox.showinfo("成功", f"已从 {file_path} 导入 {len(imported_actions)} 个动作")
                else:
                    messagebox.showwarning("警告", "文件中没有找到有效的动作")
            except Exception as e:
                messagebox.showerror("错误", f"导入失败: {e}")

    def run_actions(self):
        if not self.actions:
            messagebox.showwarning("警告", "没有可执行的动作")
            return
        if self.is_running:
            messagebox.showwarning("警告", "已有动作正在执行")
            return
        self.root.iconify()
        self.is_running = True
        self.current_action_index = 0
        self.run_thread = threading.Thread(target=self.execute_actions, daemon=True)
        self.run_thread.start()

    def execute_actions(self):
        try:
            for i in range(len(self.actions)):
                if not self.is_running:
                    break
                self.current_action_index = i
                action = self.actions[i]
                action_type = action["type"]
                if action_type == "move":
                    self.execute_move_action(action)
                elif action_type == "left_click":
                    self.execute_click_action(action, "left")
                elif action_type == "right_click":
                    self.execute_click_action(action, "right")
                elif action_type == "left_down":
                    send_mouse_event(MOUSEEVENTF_LEFTDOWN)
                elif action_type == "left_up":
                    send_mouse_event(MOUSEEVENTF_LEFTUP)
                elif action_type == "right_down":
                    send_mouse_event(MOUSEEVENTF_RIGHTDOWN)
                elif action_type == "right_up":
                    send_mouse_event(MOUSEEVENTF_RIGHTUP)
                elif action_type == "keyboard_input":
                    self.execute_keyboard_input_action(action)
                elif action_type == "delay":
                    time.sleep(action["duration"])
                elif action_type == "image_recognition":
                    self.execute_image_recognition_action(action)
                elif action_type == "key_down":
                    key = action.get("key", "")
                    if key:
                        vk_code = VK_CODES.get(key, ord(key.upper()))
                        send_key_event(vk_code, is_keyup=False)
                elif action_type == "key_up":
                    key = action.get("key", "")
                    if key:
                        vk_code = VK_CODES.get(key, ord(key.upper()))
                        send_key_event(vk_code, is_keyup=True)
                time.sleep(0.1)
            self.root.after(0, self.root.deiconify)
            self.is_running = False
            self.current_action_index = 0
        except Exception as e:
            self.root.after(0, lambda: messagebox.showerror("错误", f"执行过程中出错: {e}"))
            self.root.after(0, self.root.deiconify)
            self.is_running = False
            self.current_action_index = 0

    def execute_move_action(self, action):
        x, y = action["x"], action["y"]
        deviation = action.get("deviation", 0)
        duration = action.get("duration", 0)
        relative = action.get("relative", False)

        if deviation > 0:
            x += random.randint(-deviation, deviation)
            y += random.randint(-deviation, deviation)

        if duration > 0:
            if relative:
                steps = max(1, int(duration * 100))
                step_interval = duration / steps

                step_x = x / steps
                step_y = y / steps

                for i in range(steps):
                    if not self.is_running:
                        break

                    send_mouse_event(MOUSEEVENTF_MOVE, int(step_x), int(step_y))
                    time.sleep(step_interval)
            else:
                start_x, start_y = get_cursor_pos()
                target_x = x
                target_y = y

                steps = max(1, int(duration * 100))
                step_interval = duration / steps

                dx = (target_x - start_x) / steps
                dy = (target_y - start_y) / steps

                for i in range(steps):
                    if not self.is_running:
                        break

                    current_x = int(start_x + dx * (i + 1))
                    current_y = int(start_y + dy * (i + 1))

                    send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, current_x, current_y)
                    time.sleep(step_interval)
        else:
            if relative:
                send_mouse_event(MOUSEEVENTF_MOVE, x, y)
            else:
                send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, x, y)

    def execute_click_action(self, action, button):
        x, y = action["x"], action["y"]
        deviation = action.get("deviation", 0)
        duration = action.get("duration", 0)
        relative = action.get("relative", False)

        if deviation > 0:
            x += random.randint(-deviation, deviation)
            y += random.randint(-deviation, deviation)

        if duration > 0:
            if relative:
                steps = max(1, int(duration * 100))
                step_interval = duration / steps

                step_x = x / steps
                step_y = y / steps

                for i in range(steps):
                    if not self.is_running:
                        break

                    send_mouse_event(MOUSEEVENTF_MOVE, int(step_x), int(step_y))
                    time.sleep(step_interval)
            else:
                start_x, start_y = get_cursor_pos()
                target_x = x
                target_y = y

                steps = max(1, int(duration * 100))
                step_interval = duration / steps

                dx = (target_x - start_x) / steps
                dy = (target_y - start_y) / steps

                for i in range(steps):
                    if not self.is_running:
                        break

                    current_x = int(start_x + dx * (i + 1))
                    current_y = int(start_y + dy * (i + 1))

                    send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, current_x, current_y)
                    time.sleep(step_interval)
        else:
            if relative:
                send_mouse_event(MOUSEEVENTF_MOVE, x, y)
            else:
                send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, x, y)

        if button == "left":
            send_mouse_event(MOUSEEVENTF_LEFTDOWN)
            send_mouse_event(MOUSEEVENTF_LEFTUP)
        elif button == "right":
            send_mouse_event(MOUSEEVENTF_RIGHTDOWN)
            send_mouse_event(MOUSEEVENTF_RIGHTUP)

    def execute_keyboard_input_action(self, action):
        text = action.get("text", "")
        input_method = action.get("input_method", "常规输入")
        special_key = action.get("special_key", "无")
        hotkey = action.get("hotkey", "无")
        interval = action.get("interval", 0.1)

        try:
            if special_key != "无" and special_key in VK_CODES:
                vk_code = VK_CODES[special_key]
                send_key_event(vk_code, is_keyup=False)
                time.sleep(0.05)
                send_key_event(vk_code, is_keyup=True)

            if hotkey != "无":
                keys = hotkey.split('+')
                for key in keys[:-1]:
                    if key in VK_CODES:
                        send_key_event(VK_CODES[key], is_keyup=False)
                        time.sleep(0.05)

                if keys[-1] in VK_CODES:
                    send_key_event(VK_CODES[keys[-1]], is_keyup=False)
                    time.sleep(0.05)
                    send_key_event(VK_CODES[keys[-1]], is_keyup=True)

                for key in reversed(keys[:-1]):
                    if key in VK_CODES:
                        send_key_event(VK_CODES[key], is_keyup=True)
                        time.sleep(0.05)

            if text:
                if input_method == "剪贴板输入" or (input_method == "常规输入" and self.contains_chinese(text)):
                    pyperclip.copy(text)
                    send_key_event(VK_CODES['ctrl'], is_keyup=False)
                    time.sleep(0.05)
                    send_key_event(VK_CODES['v'], is_keyup=False)
                    time.sleep(0.05)
                    send_key_event(VK_CODES['v'], is_keyup=True)
                    time.sleep(0.05)
                    send_key_event(VK_CODES['ctrl'], is_keyup=True)
                else:
                    for char in text:
                        if len(char) == 1:
                            vk_code = ord(char.upper())
                            if 65 <= vk_code <= 90 or 48 <= vk_code <= 57:
                                send_key_event(vk_code, is_keyup=False)
                                time.sleep(0.05)
                                send_key_event(vk_code, is_keyup=True)
                                time.sleep(interval)
                            else:
                                pyperclip.copy(char)
                                send_key_event(VK_CODES['ctrl'], is_keyup=False)
                                time.sleep(0.05)
                                send_key_event(VK_CODES['v'], is_keyup=False)
                                time.sleep(0.05)
                                send_key_event(VK_CODES['v'], is_keyup=True)
                                time.sleep(0.05)
                                send_key_event(VK_CODES['ctrl'], is_keyup=True)
                                time.sleep(interval)
                        else:
                            pyperclip.copy(char)
                            send_key_event(VK_CODES['ctrl'], is_keyup=False)
                            time.sleep(0.05)
                            send_key_event(VK_CODES['v'], is_keyup=False)
                            time.sleep(0.05)
                            send_key_event(VK_CODES['v'], is_keyup=True)
                            time.sleep(0.05)
                            send_key_event(VK_CODES['ctrl'], is_keyup=True)
                            time.sleep(interval)

        except Exception as e:
            print(f"键盘输入出错: {e}")
            messagebox.showerror("错误", f"键盘输入出错: {e}")

    def execute_image_recognition_action(self, action):
        template = action["template_image"]
        threshold = action["threshold"]
        max_retries = action["max_retries"]
        retry_interval = action["retry_interval"]
        deviation = action.get("deviation", 0)
        duration = action.get("duration", 0)
        relative = action.get("relative", False)
        scale_x = action.get("scale_x", 1.0)
        scale_y = action.get("scale_y", 1.0)
        ref_mode = action.get("ref_mode", "current")
        fixed_x = action.get("fixed_x", 960)
        fixed_y = action.get("fixed_y", 540)
        screenshot_mode = action.get("screenshot_mode", "fullscreen")
        region_coords = action.get("region_coords")
        coord_left = action.get("coord_left", 0)
        coord_top = action.get("coord_top", 0)
        coord_right = action.get("coord_right", 1920)
        coord_bottom = action.get("coord_bottom", 1080)

        attempt = 0
        while self.is_running:
            attempt += 1
            try:
                region = None
                if screenshot_mode == "region" and region_coords:
                    x1, y1, x2, y2 = region_coords
                    region = (x1, y1, x2, y2)
                elif screenshot_mode == "coordinates":
                    if coord_right > coord_left and coord_bottom > coord_top:
                        region = (coord_left, coord_top, coord_right, coord_bottom)

                if region:
                    screenshot = ImageGrab.grab(bbox=region)
                else:
                    screenshot = ImageGrab.grab()

                screenshot_cv = cv2.cvtColor(np.array(screenshot), cv2.COLOR_RGB2BGR)
                result = cv2.matchTemplate(screenshot_cv, template, cv2.TM_CCOEFF_NORMED)
                min_val, max_val, min_loc, max_loc = cv2.minMaxLoc(result)

                if max_val >= threshold:
                    top_left = max_loc
                    h, w = template.shape[:2]
                    if region:
                        center_x = region[0] + top_left[0] + w // 2
                        center_y = region[1] + top_left[1] + h // 2
                    else:
                        center_x = top_left[0] + w // 2
                        center_y = top_left[1] + h // 2

                    if deviation > 0:
                        center_x += random.randint(-deviation, deviation)
                        center_y += random.randint(-deviation, deviation)

                    if relative:
                        if ref_mode == "fixed":
                            current_x, current_y = get_cursor_pos()
                            dx = center_x - fixed_x
                            dy = center_y - fixed_y
                            offset_x = int(dx * scale_x)
                            offset_y = int(dy * scale_y)

                            if duration > 0:
                                steps = max(1, int(duration * 100))
                                step_interval = duration / steps

                                step_x = offset_x / steps
                                step_y = offset_y / steps

                                for i in range(steps):
                                    if not self.is_running:
                                        break
                                    send_mouse_event(MOUSEEVENTF_MOVE, int(step_x), int(step_y))
                                    time.sleep(step_interval)
                            else:
                                send_mouse_event(MOUSEEVENTF_MOVE, offset_x, offset_y)
                        else:
                            current_x, current_y = get_cursor_pos()
                            offset_x = int((center_x - current_x) * scale_x)
                            offset_y = int((center_y - current_y) * scale_y)

                            if duration > 0:
                                steps = max(1, int(duration * 100))
                                step_interval = duration / steps

                                step_x = offset_x / steps
                                step_y = offset_y / steps

                                for i in range(steps):
                                    if not self.is_running:
                                        break
                                    send_mouse_event(MOUSEEVENTF_MOVE, int(step_x), int(step_y))
                                    time.sleep(step_interval)
                            else:
                                send_mouse_event(MOUSEEVENTF_MOVE, offset_x, offset_y)
                    else:
                        if duration > 0:
                            start_x, start_y = get_cursor_pos()
                            target_x = center_x
                            target_y = center_y

                            steps = max(1, int(duration * 100))
                            step_interval = duration / steps

                            dx = (target_x - start_x) / steps
                            dy = (target_y - start_y) / steps

                            for i in range(steps):
                                if not self.is_running:
                                    break

                                current_x = int(start_x + dx * (i + 1))
                                current_y = int(start_y + dy * (i + 1))

                                send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, current_x, current_y)
                                time.sleep(step_interval)
                        else:
                            send_mouse_event(MOUSEEVENTF_MOVE | MOUSEEVENTF_ABSOLUTE, center_x, center_y)

                    return True
                else:
                    if max_retries > 0 and attempt >= max_retries:
                        if messagebox.askyesno("识别失败", "图片识别失败，是否继续执行后续动作？"):
                            return False
                        else:
                            raise Exception("图片识别失败，用户选择停止")

                    time.sleep(retry_interval)

            except Exception as e:
                if max_retries > 0 and attempt >= max_retries:
                    raise Exception(f"图片识别失败: {e}")

                time.sleep(retry_interval)

        return False

    def contains_chinese(self, text):
        return bool(re.search('[\u4e00-\u9fff]', text))


def main():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        ctypes.windll.user32.SetProcessDPIAware()

    root = tk.Tk()
    app = AutomationTool(root)
    root.mainloop()


if __name__ == "__main__":
    main()
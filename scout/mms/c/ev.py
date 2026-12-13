import ctypes, numpy as np, os
_l=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'libev.so'))
_l.maxmin4.restype=ctypes.c_int; _l.mms4.restype=ctypes.c_int
def maxmin4(V):
    V=np.ascontiguousarray(V,dtype=np.int32); n,m=V.shape; assert n==4
    hi=int(V.sum(1).min()//4)+1
    return _l.maxmin4(V.ctypes.data_as(ctypes.c_void_p),m,hi)
def mms4(v):
    v=np.ascontiguousarray(v,dtype=np.int32); m=len(v)
    return _l.mms4(v.ctypes.data_as(ctypes.c_void_p),m,int(v.sum()//4)+1)
_l.countfeas.restype=ctypes.c_long
def countfeas(V,th):
    V=np.ascontiguousarray(V,dtype=np.int32); n,m=V.shape
    return _l.countfeas(V.ctypes.data_as(ctypes.c_void_p),m,int(th))
_l.maxmin3.restype=ctypes.c_int; _l.countfeas3.restype=ctypes.c_long
def maxmin3(V):
    V=np.ascontiguousarray(V,dtype=np.int32); n,m=V.shape; assert n==3
    return _l.maxmin3(V.ctypes.data_as(ctypes.c_void_p),m,int(V.sum(1).min()//3)+1)
def countfeas3(V,th):
    V=np.ascontiguousarray(V,dtype=np.int32)
    return _l.countfeas3(V.ctypes.data_as(ctypes.c_void_p),V.shape[1],int(th))

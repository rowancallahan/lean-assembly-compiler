/-! fuzz program -/
namespace Mu214
section
@[reducible] private
def g0 ( a b : UInt64 ) : UInt64 := a 
  
/--
 -- if
 if /- if -/ -/ private
def g1 ( a : UInt64 ) : UInt64 := ( let v1 := ( if ( 97 + ( a * 0 ) ) < ( 48 + ( a * 0 ) ) then a else a ) ; ( 255 / 0 ) ) 
  
 def g2 ( a b : UInt64 ) : UInt64 := match a with | w2 => w2 
                                                   
private
def h ( c i : UInt64 ) : UInt64 := ( ( 1000 + ( c * 0 ) ) >>> 49 ) /-- d -/ @[reducible] 
  
def f : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8 
 | 0 , x , i , o => o 
 | n + 1 , x , i , o => f n x ( i + 1 ) ( put o ( h ( rd x i ) i ) ) 
 def m ( x : List UInt8 ) : List UInt8 := f ( len' x ) x 0 [ ] 

end

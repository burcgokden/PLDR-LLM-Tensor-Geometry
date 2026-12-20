module
public import RealCore.Binary.Computation
public import RealCore.Binary.Batch0
public import RealCore.Binary.Batch1
public import RealCore.Binary.Batch2
public import RealCore.Binary.Batch3
public import RealCore.Binary.Batch4
public import RealCore.Binary.Batch5
public import RealCore.Binary.Batch6
public import RealCore.Binary.Batch7
public import RealCore.Binary.Batch8
public import RealCore.Binary.Batch9
public import RealCore.Binary.Batch10
public import RealCore.Binary.Batch11
public import RealCore.Binary.Batch12
public import RealCore.Binary.Batch13
public import RealCore.Binary.Batch14
public import RealCore.Binary.Batch15
public import RealCore.Binary.Batch16
@[expose] public section
noncomputable section
namespace IntegralSlices.Binary
set_option maxHeartbeats 50000000
set_option maxRecDepth 4096
def data (i : Nat) : Nat :=
  Nat.land 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Nat.shiftRight
  (cond (Nat.ble i 32767) (cond (Nat.ble i 16383) (cond (Nat.ble i 8191) (cond (Nat.ble i 4095) (batch0 i) (batch1 i)) (cond (Nat.ble i 12287) (batch2 i) (batch3 i))) (cond (Nat.ble i 24575) (cond (Nat.ble i 20479) (batch4 i) (batch5 i)) (cond (Nat.ble i 28671) (batch6 i) (batch7 i)))) (cond (Nat.ble i 49151) (cond (Nat.ble i 40959) (cond (Nat.ble i 36863) (batch8 i) (batch9 i)) (cond (Nat.ble i 45055) (batch10 i) (batch11 i))) (cond (Nat.ble i 57343) (cond (Nat.ble i 53247) (batch12 i) (batch13 i)) (cond (Nat.ble i 61439) (batch14 i) (cond (Nat.ble i 65535) (batch15 i) (batch16 i)))))) (2053 * (i % 8)))

end IntegralSlices.Binary

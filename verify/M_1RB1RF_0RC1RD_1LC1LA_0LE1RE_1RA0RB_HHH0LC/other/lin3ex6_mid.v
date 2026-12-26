From L3 Require lin3e221_loop lin3i37_bridge lin3w09_root lin3x03_mid.
From Coq Require Import List Arith Lia.
Local Open Scope nat_scope.
Definition late (n m hc:nat) lt qs : Prop := lin3e221_loop.level n<=16*(hc+lin3i37_bridge.tcnt lt qs)+43 /\ lin3e221_loop.level n<=16*m+43.
Definition midOrbitR n m j lc lt qs hc P g ws : Prop := lin3w09_root.midOrbitR n m j lc lt qs hc P g ws /\ late n m hc lt qs.
Definition midOrbitC n m t0 j lc lt qs hc P g ws : Prop := lin3x03_mid.midOrbitC n m t0 j lc lt qs hc P g ws /\ late n m hc lt qs.
Definition midOrbitV n m t0 j lc lt qs hc P g ws : Prop := lin3x03_mid.midOrbitV n m t0 j lc lt qs hc P g ws /\ late n m hc lt qs.
Definition all := (midOrbitR,midOrbitC,midOrbitV).

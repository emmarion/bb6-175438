From BusyCoq Require BB62.
From L3 Require lin3c1_cfast lin3c7_cross.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b2_rle lin3s3_ret lin3s7_blk lin3s14_ltape lin3s11_tape lin3e13_turn lin3e19_land lin3e19_can lin3e21_pass.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Fixpoint valG (w : list ps) : N * N := match w with [] => (0, 1) | x :: v => let '(a, m) := valG v in (offp x m + a, 4 * m + 1) end.
Definition chunkG (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hOf P Y in
  stackN (map N.of_nat (chK (chW (N.to_nat h) w))) ++ [(S0, 2); (S1, (3 + (3 * (s - (fst (valG w) + offO P h)) + 2))%N)].
Fixpoint chunksG (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkG P C s g ++ chunksG P C s d (16 * g + d) c L end.
Fixpoint dstkG (Ms : list N) : list N := match Ms with [] => [] | m :: Ms' => dstkG Ms' ++ [2; 3 + m] end.
Fixpoint joinN (l : list N) : N := match l with [] => 0 | x :: l' => x + N.shiftl (joinN l') 2048 end.
Definition x4G (P cnt : nat) (cn s d g gd : N) (L : list run) (X : list run) (Z : list titem) : lscfg :=
  (((C, stackN (dstkG (lin3c1_cfast.MdeathN2 P 2)) ++ chunksG P cn s d g cnt L, S1,
     (S0, 8) :: (S1, 6) :: (S0, 1) :: (S1, 7) :: (S0, gd) :: X), Z), []).

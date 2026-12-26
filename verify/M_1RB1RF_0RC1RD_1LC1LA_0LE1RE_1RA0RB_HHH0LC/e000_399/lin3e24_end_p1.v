From L3 Require lin3d16_comp lin3m1_shed_p1.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_comp lin3m1_shed.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e24_end.
Theorem comp_even P (e : Z) G H h : 1 <= P -> (e <= - lin3d16_comp.Tthr P)%Z -> Z.even e = true ->
  Z.of_N G = (Uout P + e)%Z -> Z.of_N H = Hblank P e 0 (N.to_nat h) ->
  Comp P G H (N.of_nat (3 + Z.to_nat (mE P e))) h.
Proof.
  intros HP Hc Hev HG HH. split; [lia|]. intros l0 r. rewrite Nat2N.id.
  exact (lin3m1_shed_p1.comp_even_x P e (N.to_nat G) (N.to_nat H) (N.to_nat h) l0 r HP Hc Hev ltac:(lia) ltac:(lia)).
Qed.

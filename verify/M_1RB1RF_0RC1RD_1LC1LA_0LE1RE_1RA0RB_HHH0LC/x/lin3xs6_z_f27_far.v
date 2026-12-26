(* lin3xs6_z_f27_far: lin3f27_far WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f27_far. *)
From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e707_cost lin3e707_train lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e740_train lin3xs6_z_e740_train lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e740_train lin3xs6_z_e740_train lin3e93_sweep.
From L3 Require Import lin3f27_far.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
Local Open Scope nat_scope.
Lemma far_units r P kk hh q p b s :
 (1<=r)%Z -> trainRoom P q p -> kk<>KV -> margin r (p4 P) kk hh q b s ->
 exists a,vtrain s (dtsN (S (S p)))=Some a /\ margin r (p4 P) kk hh (q+p+2) 2 a.
Proof.
 intros Pos (L & D & Q & U) J H.
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 assert (R:(BQ q<=Z.of_N (6*LpF (S p)))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
   pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L). lia. }
 pose proof (six_bound (S p) P ltac:(lia)) as S6.
 destruct (bank_marker r (p4 P) kk hh q b s (6*LpF (S p)) Pos (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia))
   (big_price P ltac:(lia)) Q J H
   ltac:(unfold mkGc;destruct kk,b as [|[|[|[|[|b]]]]];pose proof (N2Z.is_nonneg (6*LpF (S p)));try lia;congruence)
   (proj2 (six_bound (S p) P ltac:(lia)))) as (a & E & F).
 rewrite six_res in F. change (dtsN (S (S p))) with ((6*LpF (S p))%N::dtsN (S p)).
 cbn [vtrain]. rewrite E. replace (q+p+2) with (S q+S p) by lia.
 exact (scale_six r P kk hh (S p) Pos ltac:(lia) J ltac:(lia) (S q) a ltac:(lia) ltac:(lia) F).
Qed.

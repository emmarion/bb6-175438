From L3 Require lin3e0_fastphi lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e17_val lin3e35_hcr lin3e707_cost lin3e707_train lin3e714_step lin3e714_train lin3e727_six lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e17_val lin3e35_hcr lin3e105_skel lin3e111_int lin3e111_marg lin3e123_tg lin3e707_train lin3e707_cost lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Definition trainRoom P q p :=
 128<=p /\ p+2<=P /\ 64<=q /\ q+p+5<=limit p.
Definition endSize q p := q+p+5.
Lemma tail_train r P q p b s :
 (1<=r)%Z -> trainRoom P q p -> funding r false P q b s ->
 exists a,vtrain s (dtsN (S (S p)))=Some a /\ funding r false P (q+p+2) 2 a.
Proof.
 intros Pos (L & D & Q & U) H.
 assert (Y:q+p+5<=limit P).
 { unfold limit in *. rewrite Nat.pow_2_r in U|-*. nia. }
 assert (R:(BQ q<=Z.of_N (6*LpF (S p)))%Z).
 { rewrite N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6%Z.
   pose proof (pow4_L (S p)) as E. rewrite <-p4_eq,!p4S' in E.
   pose proof (small_cost p q L ltac:(unfold limit in U;lia)). pose proof (big_price p L). lia. }
 destruct (bank_marker r (p4 P) KE 1 q b s (6*LpF (S p)) Pos (small_cost P q ltac:(lia) ltac:(unfold limit in Y;lia))
   (big_price P ltac:(lia)) Q ltac:(discriminate) H
   ltac:(unfold mkGc;destruct b as [|[|[|[|[|b]]]]];pose proof (N2Z.is_nonneg (6*LpF (S p)));lia)
   (proj2 (six_bound (S p) P ltac:(lia)))) as (a & E & F).
 rewrite six_res in F. change (dtsN (S (S p))) with ((6*LpF (S p))%N::dtsN (S p)).
 cbn [vtrain]. rewrite E. replace (q+p+2) with (S q+S p) by lia.
 exact (scale_six r P KE 1 (S p) Pos ltac:(lia) ltac:(discriminate) ltac:(lia) (S q) a ltac:(lia) ltac:(lia) F).
Qed.

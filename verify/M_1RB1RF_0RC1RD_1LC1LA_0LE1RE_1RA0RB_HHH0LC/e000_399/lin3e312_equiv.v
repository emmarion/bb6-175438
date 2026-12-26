From L3 Require lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_index lin3e259_linked lin3e259_shape lin3e263_age lin3e27_geo lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table lin3e290_sizes lin3e302_rise lin3e303_exact lin3e312_test lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e259_index lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e290_sizes lin3e302_rise lin3e27_geo lin3e303_exact lin3e312_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint zero_dates n z Q :=
 match n with
 | 0=>True
 | S k=>clockAt Q=0 /\ zero_dates k (over z) (age z Q)
 end.
Local Opaque vL first_input lin3e257_budget.betweenD local_price lin3e290_peak.fits_at upward lin3e39_inst.lamT lin3e38_lvl.PL.
Theorem prices_equiv n (D:nat->ldat) z Q r s t top ka i q :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> zero_dates n z Q ->
 (forall h,numeric_row ka (i+h) (D h)) -> before z=n ->
 (sized n D z Q r q <->
   prices_fit ka i n (source z) Q (vL (dlam (D 0)) (dkap (D 0)) r) q).
Proof.
 revert D z Q r s t i q. induction n as [|n IH];intros D z Q r s t i q ds L K T R X W G Z1;
 pose proof (G 0) as Num;rewrite Nat.add_0_r in Num.
 - exact (local_equiv ka i (source z) Q q (D 0) r (proj1 L) Num).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   assert (Z0:clockAt Q=0) by exact (proj1 W). cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) Ch (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u hi t (S i) (q/4)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) X (proj2 W)) as Next.
   assert (Num1:forall h,numeric_row ka (S i+h) ((fun j=>D (S j)) h)).
   { intro h. replace (S i+h) with (i+S h) by lia. exact (G (S h)). }
   assert (U:before (over z)=n) by (unfold over;cbn [before];rewrite Z1;reflexivity).
   specialize (Next Num1 U).
   cbn [sized prices_fit]. rewrite Inc,Next,Transfer.
   apply both_tests.
   + exact (local_equiv ka i (source z) Q q (D 0) r (proj1 L) Num).
   + assert (Time:age z Q=upperTime (source z) Q).
     { destruct z as [m h a]. cbn [before] in Z1. subst h. apply age_lower. }
     unfold pass_weight. rewrite Time,(proj1 Num),(proj1 (proj2 Num)). reflexivity.
Qed.

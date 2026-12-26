From L3 Require lin3e257_counts lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e27_geo lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table lin3e290_sizes lin3e302_rise lin3e303_exact lin3e303_number lin3e304_many lin3e38_lvl lin3e38_up lin3e39_inst lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e38_up lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e39_inst lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e290_sizes lin3e302_rise lin3e27_geo lin3e303_number lin3e303_exact lin3e304_many.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint scan ka A b J i n V {struct n} :=
 let B:=row_check ka A b i n J V in
 match n with
 | 0=>B
 | S p=>B /\ scan ka A b J (S i) p
     (upward (PL ka (S i)) (lamT i) (marks A b i n) V)
 end.
Local Opaque vL first_input lin3e257_budget.betweenD row_check lin3e290_peak.fits_at upward lamT PL marks.
Theorem scan_equiv n (D:nat->ldat) z Q r s t top ka A b i J :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> on_time n z Q ->
 0<J -> (forall h,numeric_row ka (i+h) (D h)) ->
 z=Stamp (row_mode A b i) n 1 -> Q=row_date b i n ->
 (sized n D z Q r (J*4^S n) <->
   scan ka A b J i n (vL (dlam (D 0)) (dkap (D 0)) r)).
Proof.
 revert D z Q r s t i. induction n as [|n IH];intros D z Q r s t i ds L K T R X W H G Z1 Z2;
 pose proof (G 0) as Num;rewrite Nat.add_0_r in Num.
 - subst z Q. exact (many_turns ka A b i 0 J (D 0) r H (proj1 L) Num).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   assert (Inc:first_input (D 0) z Q r=u) by exact (proj2 E).
   assert (Y:J*4^S (S n)/4=J*4^S n).
   { rewrite (Nat.pow_succ_r' 4 (S n)),(Nat.mul_comm 4),Nat.mul_assoc,Nat.div_mul by lia. reflexivity. }
   pose proof (first_weight (D 0) (D 1) s r u (proj1 L) Ch (proj1 T) R (proj1 Init)
     (eq_trans (proj1 (proj2 B)) Z0)) as Transfer.
   rewrite M in Transfer.
   pose proof (IH (fun i=>D (S i)) (over z) (age z Q) u hi t (S i)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) X (proj2 W) H) as Next.
   assert (Num1:forall h,numeric_row ka (S i+h) ((fun j=>D (S j)) h)).
   { intro h. replace (S i+h) with (i+S h) by lia. exact (G (S h)). }
   assert (Mode:over z=Stamp (row_mode A b (S i)) n 1).
   { rewrite Z1,<-next_mode. reflexivity. }
   assert (Time:age z Q=row_date b (S i) n).
   { rewrite Z1,Z2,age_lower,next_row_date. reflexivity. }
   specialize (Next Num1 Mode Time).
   cbn [sized scan]. rewrite Y,Inc,Next,Transfer.
   apply both_tests.
   + rewrite Z1,Z2. exact (many_turns ka A b i (S n) J (D 0) r H (proj1 L) Num).
   + assert (Count:countAt (source z) Q=marks A b i (S n)).
     { rewrite Z1,Z2. exact (proj1 (markers_exact _ _ _ _)). }
     rewrite Count,(proj1 Num),(proj1 (proj2 Num)). reflexivity.
Qed.

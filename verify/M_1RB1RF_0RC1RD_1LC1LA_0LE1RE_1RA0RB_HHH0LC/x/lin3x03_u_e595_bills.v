From L3 Require lin3e20_zone lin3e223_place lin3e255_tick lin3e257_div lin3e259_index lin3e34_tr lin3e38_fin lin3e41_cyc lin3e41_tow lin3e505_clock lin3e505_raw lin3e525_pass lin3e525_tick lin3h15_base lin3h15_e504_class lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_clock lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h15_e525_root lin3h17_e546_cut lin3h17_e546_gate lin3x03_pay lin3x03_u_e546_all.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_div lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e255_tick lin3e259_index lin3e38_fin lin3e223_place lin3e20_zone lin3e505_clock lin3e41_cyc.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e525_pass.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e20_zone lin3e505_clock lin3e505_raw lin3e525_pass lin3e255_tick lin3e41_cyc.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e504_hist.due.
From L3 Require Import lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step lin3h15_e505_clock lin3h15_e525_depth lin3h15_e525_root lin3h15_e525_plan lin3h17_e546_gate lin3h17_e546_cut.
Local Opaque exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
Theorem priced_tick ka Q v z z' :
 6<=ka -> matureLine ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 call ka Q v z z' ->
 fundsAt ka (S Q) (advance ka Q v) /\
 Rise (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z').
Proof.
 intros K ML H O B C.
 pose proof (old_enough Q _ O) as M.
 destruct v as [[[m G] a] b]. change (m<=Q) in M.
   apply (proj1 (limit_iff _ _ K)) in H.
   pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
   destruct (all_dates _ _ _ _ _ _ K ML H O) as [L F].
   assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
   pose proof (lvk2_K ka ltac:(lia)) as D. fold (upperP ka) in D.
   assert (W:forall i j k,budgeted (root ka i j k) (due ka Q) (writes ka Q m)).
   { assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))). }
   set (rs:=writes ka Q m) in *.
   destruct a as [g|].
   + assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m)
       by exact (last_out _ _ _ K M).
     destruct b as [gf|];destruct B as (E & B);subst G.
     * destruct C as ((i & j & k & Pay) & A).
       split.
       { destruct Pay as (_ & _ & U & J).
         change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
         change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
         change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
       rewrite <-Y in F,Pay,A.
       pose proof (RiseCarry (root ka i j k) (due ka Q) rs g gf z z' (W i j k)
           (conj eq_refl B) F Pay A) as R.
       change (dP (root ka i j k)) with (upperP ka) in R.
       unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
       exact R.
     * change (z'=z) in C. subst z'. split.
       { pose proof (raw_merge _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ g z (conj eq_refl B) L) as T.
         cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),drop_row in T by assumption. exact (proj2 (T F)). }
       rewrite <-Y in F.
       pose proof (RiseMerge (root ka 0 0 0) (due ka Q) rs g z (W 0 0 0) (conj eq_refl B) F) as R.
       change (dP (root ka 0 0 0)) with (upperP ka) in R.
       unfold mgS,rs in R. rewrite last_out,drop_row in R by assumption. exact R.
   + change (z'=z) in C. subst z'.
     split.
     { pose proof (raw_place _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ G b z B L) as T.
       cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),rewrite_row in T by assumption. exact (proj2 T). }
     pose proof (RisePlace (root ka 0 0 0) (due ka Q) rs G b z (W 0 0 0) B) as R.
     change (dP (root ka 0 0 0)) with (upperP ka) in R.
     unfold plS,rs in R. rewrite last_out,rewrite_row in R by assumption. exact R.
Qed.
Theorem priced_bills ka Q q v z w z' :
 6<=ka -> matureLine ka -> rootLimit ka (Q+q) -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K ML. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (priced_tick ka Q v z t K ML (prior_limit ka Q (Q+S q) K ltac:(lia) H) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) _ t H (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
End Line.

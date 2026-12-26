From L3 Require lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_gate lin3e257_jump lin3e257_peak lin3e258_scale lin3e263_age lin3e263_rule lin3e263_scheme lin3e287_orbit lin3e287_single lin3e288_class lin3e288_lifts lin3e289_part lin3e290_funds lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget.
Import ListNotations.
From L3 Require Import lin3e263_age lin3e258_scale lin3e257_counts lin3e263_scheme lin3e263_rule lin3e257_jump lin3e257_peak lin3e287_single lin3e287_orbit lin3e257_gate lin3e288_lifts lin3e288_class lin3e289_part lin3e290_funds.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque localNext betweenD scaleR lin3e273_local.payable.
Lemma any_orbit d e s r u mode Q q :
 LvD d -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 row_paid d r (brief s) q ->
 let x:=atR d q (r,brief s) in
 exists t w, InvLd d t /\ Firstd d (fst x) (rsOf t) /\
 betweenD d e t w /\ dated mode (Q+q) (brief t) /\ brief t=snd x.
Proof.
 intros D K J H F B A. induction q as [|q IH];intro G.
 - exists s,u. rewrite Nat.add_0_r. exact (conj H (conj F (conj B (conj A eq_refl)))).
 - destruct (IH (fun i L=>G i ltac:(lia))) as (t & w & T & R & U & Y & E).
   pose proof (G q (le_n _)) as P. cbv zeta in P. rewrite <-E in P.
   destruct (single_row _ _ _ _ _ _ _ D K J T R U Y P)
       as (_ & post & T1 & R1 & U1 & M).
   exists post,(if fullAt (Q+q) then scaleR e w else w).
   split;[exact T1|]. split;[exact R1|]. split;[exact U1|]. rewrite M,E.
   split;[|reflexivity]. replace (Q+S q) with (Q+q+1) by lia.
   rewrite E in Y. apply dated_step. exact Y.
Qed.
Definition fits_at d mode Q r q :=
 0<q -> (outR d (affineAt d r (q-1)) (countAt mode (Q+(q-1)))<=dM d)%Z.
Lemma last_test d mode Q r v q :
 LvD d -> dated mode Q v -> (maximum d q r v <-> fits_at d mode Q r q).
Proof.
 intros D (A & C & M). unfold maximum,fits_at,sizeTest.
 pose proof (proj1 (proj2 D)) as L.
 rewrite jump_exact,balance_index,markers_at,C,M,marker_step by assumption.
 reflexivity.
Qed.
Local Opaque sizeTest atR maximum.
Theorem row_maximum d e s r u mode Q q :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated mode Q (brief s) ->
 regular d -> gates d ->
 (row_paid d r (brief s) q <-> fits_at d mode Q r q).
Proof.
 intros D E K J H R B A W F. rewrite <-(last_test d mode Q r _ q D A).
 split;[intro X;exact (proj1 (partial_needed _ _ _ _ D X))|].
 intro M. pose proof (earlier d q r _ D (input_nonneg _ _ _ D H R) M) as Bound.
 assert (All:forall k,k<=q -> row_paid d r (brief s) k).
 { induction k as [|k IH];intros L i I0;[lia|].
   specialize (IH ltac:(lia)).
   destruct (Nat.eq_dec i k) as [->|N];[|exact (IH i ltac:(lia))].
   destruct (any_orbit d e s r u mode Q k D K J H R B A IH)
     as (t & w & T & Y & U & _ & Eq).
   specialize (Bound k L). set (x:=atR d k (r,brief s)) in *.
   rewrite (surjective_pairing x),<-Eq in Bound.
   cbv zeta. rewrite <-Eq.
   exact (proj2 (linked_payable _ _ _ _ _ D E J W F T Y U) Bound). }
 exact (All _ (le_n _)).
Qed.

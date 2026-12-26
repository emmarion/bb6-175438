From L3 Require lin3e257_counts lin3e257_free lin3e257_jump lin3e258_scale lin3e263_age lin3e263_rule lin3e263_scheme lin3e283_age lin3e287_test lin3e288_table lin3e289_lower lin3e289_zero lin3e294_gate lin3e295_lift lin3e38_up lin3e41_tow.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e41_tow lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_free lin3e263_rule lin3e257_counts lin3e258_scale lin3e289_lower lin3e288_table lin3e283_age lin3e287_test lin3e294_gate lin3e257_jump lin3e289_zero lin3e295_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque prior_income rise affineAt lin3e257_gate.outR lin3e290_peak.fits_at.
Theorem summit_correct n (D:nat->ldat) mode Q r i top s t e :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> uniform n D ->
 synced n (Stamp mode n 0) Q i -> extra ds e mode (Q+i)=[e] ->
 lower_sizes n D mode Q r i ->
 fits_below n D mode (Q+i) (affineAt (D 0) r i) /\
 last_counter n D mode (Q+i) (affineAt (D 0) r i)=summit n D mode Q r i.
Proof.
 revert D mode Q r i s t. induction n as [|n IH];intros D mode Q r i s t ds L K T F X U Y Full Test.
 - exact (conj I eq_refl).
 - destruct X as [A Next]. destruct t as [|z t];[contradiction|].
   unfold ds in Full. cbn [extra row_tail] in Full.
   destruct (fullAt (Q+i)) eqn:C;[|discriminate].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   destruct (U 0 ltac:(lia)) as [W G].
   destruct Y as [[Clock Low] Y]. rewrite age_lower in Y. rewrite lost_zero in Low.
   destruct Test as [Fit Rest].
   destruct (income_step _ _ _ _ _ _ _ _ (proj1 L) (proj1 (proj2 (proj2 L))) K J W G
       (proj1 T) F (proj1 Init) A Clock C Fit) as [B R].
   pose proof (upper_add mode Q i Clock Low) as Eq.
   rewrite Eq in Full. rewrite B in Rest.
   destruct (IH (fun j=>D (S j)) (older mode) (upperTime mode Q) u (i/4) z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Y Full Rest)
     as [Fits Same].
   cbn [fits_below last_counter summit]. rewrite R,Eq,B.
   split;[split;[|exact Fits]|exact Same].
   specialize (Fit (Nat.lt_0_succ i)). replace (S i-1) with i in Fit by lia. exact Fit.
Qed.

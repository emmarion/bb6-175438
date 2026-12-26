From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e277_rows lin3e258_forecast lin3e41_tow lin3e263_scheme lin3e263_age.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e257_gate lin3e257_budget lin3e273_local lin3e259_origin lin3e257_free lin3e257_peak lin3e263_rule lin3e259_linked lin3e257_counts lin3e263_tick lin3e259_shape lin3e258_scale lin3e288_table lin3e290_funds lin3e287_test.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rise d mode Q r := incoming d 3 (countAt mode Q) r.
Fixpoint fits_below n (D:nat->ldat) mode Q r {struct n} :=
 match n with
 | 0=>True
 | S k=>(outR (D 0%nat) r (countAt mode Q)<=dM (D 0%nat))%Z /\
   fits_below k (fun i=>D (S i)) (older mode) (upperTime mode Q) (rise (D 0) mode Q r)
 end.
Fixpoint last_counter n (D:nat->ldat) mode Q r {struct n} :=
 match n with
 | 0=>r
 | S k=>last_counter k (fun i=>D (S i)) (older mode) (upperTime mode Q) (rise (D 0) mode Q r)
 end.
Definition edge_test n (D:nat->ldat) mode Q r top :=
 let u:=last_counter n D mode Q r in
 fits_below n D mode Q r /\ payable (D n) u top /\ last_test (D n) u top.
Local Opaque forecast incoming recover outR payable last_test.
Lemma edge_iff n (D:nat->ldat) mode Q r top s t e :
 let ds:=D 0::row_tail n D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 timed ds (s::t) mode Q top -> uniform n D -> extra ds e mode Q=[e] ->
 (stop_checks ds mode Q r top <-> edge_test n D mode Q r top).
Proof.
 revert D mode Q r s t. induction n as [|n IH];intros D mode Q r s t ds L K T F X U Full.
 - unfold ds in Full. cbn [extra row_tail] in Full. destruct (fullAt Q) eqn:C;[|discriminate].
   unfold ds,edge_test. cbn [stop_checks row_tail valueAt last_counter fits_below].
   rewrite C. tauto.
 - destruct X as [A Y]. destruct t as [|z t];[contradiction|].
   unfold ds in Full. cbn [extra row_tail] in Full. destruct (fullAt Q) eqn:C;[|discriminate].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   cbv zeta in E. rewrite P,M in E.
   destruct (U 0 ltac:(lia)) as [W G].
   pose proof (linked_payable _ _ _ _ _ (proj1 L) (proj1 (proj2 (proj2 L))) J W G
     (proj1 T) F (proj1 Init)) as Pay.
   unfold sizeTest in Pay. cbn [fst snd] in Pay. rewrite marker_brief,M in Pay.
   pose proof (IH (fun i=>D (S i)) (older mode) (upperTime mode Q) u z t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Y (fun i I0=>U (S i) ltac:(lia)) Full) as V.
   unfold ds,edge_test. cbn [stop_checks row_tail valueAt fits_below last_counter].
   rewrite C,(proj1 E).
   assert (R:rise (D 0) mode Q r=u).
   { unfold rise. unfold fullAt in C. apply Nat.eqb_eq in C. rewrite <-C. exact (proj2 E). }
   rewrite R.
   destruct (full_form _ _ _ A C) as (rs & B & g & gf & ->).
   assert (Link:payable (D 0) r (brief (rs,B,Some g,Some gf)) ->
     forecast (D 0) r (brief (rs,B,Some g,Some gf))=u).
   { exact (paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init). }
   unfold edge_test in V.
   split.
   + intros (_ & H & Z0). rewrite (Link H) in Z0.
     destruct (proj1 V Z0) as (I0 & A1 & A2). exact (conj (conj (proj1 Pay H) I0) (conj A1 A2)).
   + intros ((H & I0) & A1 & A2). pose proof (proj2 Pay H) as B0.
     rewrite (Link B0). exact (conj eq_refl (conj B0 (proj2 V (conj I0 (conj A1 A2))))).
Qed.

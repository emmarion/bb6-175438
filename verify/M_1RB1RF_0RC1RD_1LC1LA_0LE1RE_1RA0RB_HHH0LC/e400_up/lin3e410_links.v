From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_gate lin3e257_link lin3e257_peak lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_rule lin3e263_tick lin3e273_lift lin3e273_local lin3e280_gap lin3e281_clear lin3e282_row lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e290_funds lin3e294_gate lin3e38_up lin3e390_depth lin3e391_column lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_counts lin3e257_free lin3e258_scale lin3e258_forecast lin3e259_shape lin3e259_linked lin3e283_age lin3e283_scheme lin3e287_test lin3e390_depth lin3e283_test lin3e263_rule lin3e288_table lin3e294_gate lin3e263_tick lin3e257_link lin3e273_local lin3e290_funds lin3e391_column lin3e280_gap lin3e281_clear lin3e282_row lin3e273_lift.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque forecast outR payable lin3e259_origin.incoming coin empty_row.
Theorem cleared_links h (D:nat->ldat) z Q r top s t e a :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> uniform h D -> appendRow ds e z Q<>[] ->
 column_fits h D z Q r -> (sizeTest (D h) (column_input h D z Q r,top)<=dM (D h))%Z ->
 top_reserve ds a ->
 let out:=cleared ds (s::t) r a in
 TInv ds out /\ match out with []=>False | st::_=>begins st r end.
Proof.
 revert D z Q r s t. induction h as [|h IH];intros D z Q r s t ds L K T F X U Full Fit End Cap.
 - destruct X as (A & -> & E).
   change ((if fullAt Q then [e] else [])<>[]) in Full.
   destruct (fullAt Q) eqn:C;[|contradiction].
   destruct (full_form _ _ _ A C) as (rs & G & g & f & ->).
   rewrite <-E in End. unfold sizeTest in End. cbn [column_input fst snd] in End.
   rewrite marker_brief in End.
   pose proof (proj2 (scalar_room (D 0) _ _ (proj1 L) (proj1 T) F) End) as Room.
   destruct (row_link _ _ _ a (proj1 L) (proj1 T) F Room Cap) as (I0 & Hd).
   split;[exact (conj I0 (conj I I))|exact Hd].
 - destruct X as [A Next]. destruct t as [|p t];[contradiction|].
   change ((if fullAt Q then appendRow (row_tail (S h) D) e (over z) (age z Q) else [])<>[]) in Full.
   destruct (fullAt Q) eqn:C;[|contradiction].
   pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
   destruct (U 0 ltac:(lia)) as [W G].
   pose proof (proj2 (linked_summary (D 0) (D 1) s u r (proj1 L) K (proj1 Init) F)) as E.
   destruct (proj2 A) as [P M]. rewrite brief_phase in P. rewrite marker_brief in M.
   unfold fullAt in C. apply Nat.eqb_eq in C. rewrite P,M,C in E.
   destruct Fit as [B Fit].
   assert (Pay:payable (D 0) r (brief s)).
   { apply (proj2 (linked_payable _ _ _ _ _ (proj1 L) (proj1 (proj2 (proj2 L))) J W G
      (proj1 T) F (proj1 Init))). unfold sizeTest. cbn [fst snd]. rewrite marker_brief,M. exact B. }
   change (rise (D 0) (source z) Q r=u) in E.
   cbn [column_input] in End. rewrite E in Fit,End.
   pose proof (IH (fun j=>D (S j)) (over z) (age z Q) u p t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Full Fit End Cap) as Run.
   apply Nat.eqb_eq in C.
   destruct (full_form _ _ _ A C) as (rs & m & g & f & ->).
   pose proof (paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init Pay) as Eq.
   rewrite <-Eq in Init,Run.
   destruct Run as (T1 & Hd1).
   destruct (paid_room _ _ _ _ _ _ (proj1 L) (proj1 T) F Pay) as (R & Z0 & Fund & _ & B0).
   set (s:=(rs,m,Some g,Some f)) in *.
   destruct (row_link (D 0) r s (coin (D 0) r s) (proj1 L) (proj1 T) F R B0) as (I0 & Hd).
   pose proof (proj2 (routed _ _ rs m g f p r _ (proj1 L) J Init F R
      (proj1 (proj2 (proj2 Fund))))) as Link. rewrite Z0 in Link.
   split;[|exact Hd]. split;[exact I0|]. split;[|exact T1].
   apply (outgoing_link (D 0) (D 1) (row_tail h (fun j=>D (S j))) _ _ _
     (forecast (D 0) r (brief s)) J).
   + exact (Link I0).
   + exact Hd1.
Qed.
Lemma full_age d ds e z Q : appendRow (d::ds) e z Q<>[] -> fullAt Q=true.
Proof. cbn [appendRow]. destruct (fullAt Q);[reflexivity|contradiction]. Qed.
Theorem cleared_schedule ds ss mode Q top r a e :
 scheduled ds ss mode Q top -> appendRow ds e mode Q<>[] ->
 scheduled ds (cleared ds ss r a) mode (Q+1) (empty_top top a).
Proof.
 revert ss mode Q r. induction ds as [|d ds IH];intros ss z Q r T H;[contradiction|].
 destruct ss as [|s t];[contradiction|].
 destruct T as (A & T). pose proof (full_age _ _ _ _ _ H) as C.
 cbn [appendRow] in H. rewrite C in H.
 split;[exact (empty_dated _ _ _ _ _ _ A C)|].
 destruct ds as [|f ds].
 - destruct T as (-> & <-). split;[reflexivity|apply empty_fields].
 - pose proof (full_age _ _ _ _ _ H) as V.
   assert (M:lost z<=Q/4).
   { destruct (Nat.le_gt_cases (lost z) (Q/4));[assumption|].
     replace (age z Q) with 0 in V by (unfold age;lia). discriminate. }
   cbn [cleared]. rewrite (age_full z Q C M). exact (IH t _ _ _ T H).
Qed.

From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_peak lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_rule lin3e263_tick lin3e273_local lin3e281_clear lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e290_funds lin3e294_gate lin3e299_pay lin3e300_plan lin3e38_up lin3e390_depth lin3e391_column lin3e41_tow lin3e431_pay.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_counts lin3e257_free lin3e258_scale lin3e258_forecast lin3e259_shape lin3e259_linked lin3e283_scheme lin3e287_test lin3e390_depth lin3e283_test lin3e288_table lin3e294_gate lin3e263_tick lin3e273_local lin3e290_funds lin3e391_column lin3e431_pay lin3e299_pay lin3e300_plan lin3e281_clear lin3e283_age lin3e263_rule.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint dates_ready h z Q :=
 match h with
 | 0 => True
 | S k => lost z<=Q/4 /\ dates_ready k (over z) (age z Q)
 end.
Local Opaque forecast lin3e257_gate.outR payable lin3e259_origin.incoming.
Theorem reset_column h (D:nat->ldat) z Q r top s t e :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> uniform h D -> appendRow ds e z Q<>[] ->
 dates_ready h z Q -> column_fits h D z Q r -> final_payment (D h) (column_input h D z Q r) top ->
 scheduled ds (reset_rows ds (s::t) r) z (Q+1)
   (reset_top (D h) (column_input h D z Q r) top).
Proof.
 revert D z Q r s t. induction h as [|h IH];intros D z Q r s t ds L K T F X U Full Dates Fit End.
 - destruct X as (A & -> & E). subst top. destruct s as [[[rs G] [g|]] [gf|]];try exact (False_rect _ (proj1 (proj2 End))).
   split;[exact (dated_reset (D 0) (source z) Q r rs G g gf A)|].
   split;[reflexivity|exact (empty_fields (D 0) r _ _)].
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
   cbn [column_input] in End |- *. rewrite E in Fit,End |- *.
   pose proof (IH (fun j=>D (S j)) (over z) (age z Q) u p t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Full (proj2 Dates) Fit End) as Run.
   apply Nat.eqb_eq in C.
   destruct (full_form _ _ _ A C) as (rs & m & g & f & ->).
   rewrite <-(paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init Pay) in Run |- *.
   split;[exact (dated_reset (D 0) (source z) Q r rs m g f A)|].
   rewrite (age_full z Q C (proj1 Dates)). exact Run.
Qed.

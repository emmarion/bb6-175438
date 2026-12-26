From L3 Require lin3e20_zone lin3e213_train lin3e230_cost lin3e257_budget lin3e257_counts lin3e257_free lin3e257_gate lin3e257_peak lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_rule lin3e263_tick lin3e273_local lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_class lin3e288_table lin3e290_funds lin3e292_price lin3e294_gate lin3e297_weight lin3e38_up lin3e390_depth lin3e391_column lin3e391_margin lin3e391_narrow lin3e391_range lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e42_fast lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_gate lin3e257_peak lin3e257_counts lin3e257_free lin3e258_scale lin3e258_forecast lin3e259_shape lin3e259_linked lin3e283_age lin3e283_scheme lin3e287_test lin3e390_depth lin3e283_test lin3e263_rule lin3e288_table lin3e294_gate lin3e263_tick lin3e273_local lin3e290_funds lin3e391_column lin3e297_weight lin3e292_price lin3e391_narrow lin3e391_margin lin3e391_range lin3e230_cost lin3e288_class lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition light d r (v:fields) :=
 let '(j,_,a,b):=v in
 match a,b with
 | Some g,Some f =>
   (Z.of_nat (weight (dP d) (outR d r j) g (Z.to_N (thirdGap (dP d) f)))<=8*p4 (S (Pnx (dP d))))%Z
 | _,_=>False
 end.
Lemma hit_light d r e top :
 LvD d -> RegA (dP d) -> (sizeTest d (r,top)<=dM d)%Z ->
 gap_band (dP d) e (gap_at (dP d) top) -> narrow d r top -> light d r top.
Proof.
 destruct top as [[[j G] [g|]] [f|]];intros L R S0 H N;try contradiction.
 change (outR d r j<=dM d)%Z in S0.
 change (gap_band (dP d) e (thirdGap (dP d) f)) in H.
 pose proof (max_width _ L). pose proof (four_pos e). unfold gap_band in H.
 apply weight_limit;[exact R|lia|exact (proj1 N)|rewrite Z2N.id by lia;lia].
Qed.
Fixpoint light_rows ds ss r {struct ds} : Prop :=
 match ds,ss with
 | d::tail,s::t =>
   match tail with
   | []=>light d r (brief s)
   | _::_=>light_rows tail t (forecast d r (brief s))
   end
 | _,_=>False
 end.
Local Opaque forecast outR payable light lin3e259_origin.incoming.
Theorem light_column h (D:nat->ldat) z Q r top s t e :
 let ds:=descriptors h D in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q top -> uniform h D -> appendRow ds e z Q<>[] ->
 column_fits h D z Q r -> light (D h) (column_input h D z Q r) top ->
 light_rows ds (s::t) r.
Proof.
 revert D z Q r s t. induction h as [|h IH];intros D z Q r s t ds L K T F X U Full Fit End.
 - destruct X as (_ & -> & E). change (light (D 0) r (brief s)). rewrite E. exact End.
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
     (initial_first _ _ _ _ _ J Init) Next (fun j I0=>U (S j) ltac:(lia)) Full Fit End) as Run.
   apply Nat.eqb_eq in C.
   destruct (full_form _ _ _ A C) as (rs & m & g & f & ->).
   rewrite <-(paid_forecast _ _ _ _ _ _ _ _ _ (proj1 L) J (proj1 T) F Init Pay) in Run.
   exact Run.
Qed.

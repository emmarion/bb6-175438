From L3 Require lin3e20_zone lin3e257_budget lin3e257_counts lin3e257_forget lin3e257_free lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e277_rows lin3e283_age lin3e283_scheme lin3e287_clock lin3e287_limit lin3e287_test lin3e288_table lin3e292_room lin3e297_band lin3e297_miss lin3e297_offer lin3e38_up lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e257_forget lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e283_age lin3e283_scheme lin3e287_limit lin3e42_fast lin3e20_zone lin3e287_clock lin3e287_test lin3e288_table lin3e297_band lin3e297_miss lin3e297_offer lin3e292_room lin3e277_rows lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Fixpoint terminal_input n (D:nat->ldat) z Q r {struct n} :=
 match n with
 | 0=>r
 | S k=>terminal_input k (fun i=>D (S i)) (over z) (age z Q) (first_input (D 0) z Q r)
 end.
Definition outside d e r v p :=
 let q:=S (Pnx (dP d)) in let t:=atR d 3 (r,v) in
 ~open_row d e r v /\
 (prices d 1 r v ->
   (8*p4 q<new_offer d r v<200*p4 (dP e+dP e))%Z /\
   (p4 (p+q)<=2*new_offer d r v<=16386*p4 (p+q))%Z /\
   ~lin3e277_rows.last_test d (fst t) (snd t)).
Local Opaque lin3e288_row.endpoints prices fixedClass.
Theorem period_obstruction n (D:nat->ldat) z Q r s t j G p :
 let ds:=D 0::row_tail n D in let v:lin3e257_budget.fields:=(j,G,None,None) in
 let d:=D n in let e:=D (S n) in let P:=dP d in
 TowD ds -> fixedClass (D 0) -> TInv ds (s::t) -> Firstd (D 0) r (rsOf s) ->
 scheduled ds (s::t) z Q v -> on_time n z Q ->
 RegA P -> dP e=Pnx P -> RegA (dP e) -> (0<=dM e)%Z ->
 separation (S (Pnx P)) p -> between_sizes P p G ->
 ~checks_at n D z Q r v /\ outside d e (terminal_input n D z Q r) v p.
Proof.
 revert D z Q r s t. induction n as [|n IH];intros D z Q r s t ds v d e P L K T R X W A E0 F N U V.
 - destruct X as [_ [_ Eq]].
   pose proof (no_open d e r s j G p (proj1 L) A E0 F N U V (proj1 T) R Eq) as M.
   exact (conj (proj1 M) M).
 - destruct t as [|b t];[destruct X as [_ X];contradiction|].
   destruct X as [B X]. pose proof (proj1 (proj2 L)) as J.
   destruct (link_exists _ _ _ _ _ _ J T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 B) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   pose proof (first_date _ _ _ W) as Z0. cbv zeta in E. rewrite C,M,Z0 in E.
   change (start_fields (D 0) z Q r=brief s /\ first_input (D 0) z Q r=u) in E.
   cbn [checks_at terminal_input]. rewrite (proj2 E).
   destruct (IH (fun i=>D (S i)) (over z) (age z Q) u b t
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 J))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ J Init) X (proj2 W) A E0 F N U V) as [Y Z1].
   split;[intros [_ H];exact (Y H)|exact Z1].
Qed.

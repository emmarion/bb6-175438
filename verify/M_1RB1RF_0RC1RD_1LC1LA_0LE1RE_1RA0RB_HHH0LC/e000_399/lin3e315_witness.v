From L3 Require lin3e221_loop lin3e257_counts lin3e257_free lin3e257_measured lin3e258_forecast lin3e258_scale lin3e259_block lin3e259_linked lin3e259_shape lin3e283_age lin3e283_live lin3e283_scheme lin3e287_test lin3e313_column lin3e313_peel lin3e38_k2 lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e257_free lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e259_block lin3e221_loop lin3e283_age lin3e283_scheme lin3e283_live lin3e257_measured lin3e287_test.
Import ListNotations.
From L3 Require Import lin3e38_k2 lin3e313_peel lin3e313_column.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque next_cash lin3e259_origin.incoming lin3e259_origin.recover lin3e257_budget.betweenD.
Lemma observe n (D:nat->ldat) st t z Q r top h :
 let rows:=D 0::row_tail n D in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 h<=n -> witnessed (target h D z Q r) (st::t) h.
Proof.
 revert n D st t z Q r. induction h as [|h IH];intros n D st t z Q r rows L K T R X H.
 - split;[exact (proj1 L)|]. exists st. refine (conj eq_refl (conj (proj1 T) (conj R _))).
   rewrite <-marker_brief. exact (proj2 (proj2 (proj1 X))).
 - destruct n as [|n];[lia|]. destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,M in E.
   assert (J:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-J in Init. set (D':=fun i=>D (S i)).
   pose proof (IH n D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) (proj2 X) (le_S_n _ _ H)) as U.
   change (witnessed (target (S h) D z Q r) (hi::t) h) in U.
   destruct (target (S h) D z Q r) as [[d x] i]. exact U.
Qed.
Theorem dated_witness k (D:nat->ldat) n N l Rt A z Q top c h :
 let ka:=level n in let r:=currentR ka A Q in
 let rows:=D 0::row_tail k D in let ss:=rows_at rows z Q r top in
 (exists v, D 0=lowD ka v) -> TowD rows ->
 DatedInv n N l Rt rows A z Q top c ->
 h<=k -> witnessed (target h D z Q r) ss h.
Proof.
 intros ka r rows ss [v V] L [X T] H.
 fold ka r ss in X,T. destruct ss as [|st t];[exact (False_rect _ (proj1 (proj2 T)))|].
 assert (K:fixedClass (D 0)) by (rewrite V;exact (hres2_K ka ltac:(unfold ka,level;lia))).
 assert (R:Firstd (D 0) r (rsOf st)) by (rewrite V;exact (proj2 (proj1 (proj2 T)))).
 exact (observe k D st t z Q r top h L K (proj1 T) R X H).
Qed.

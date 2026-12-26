From BusyCoq Require BB62.
From L3 Require lin3e257_counts lin3e257_free lin3e257_gate lin3e258_forecast lin3e258_scale lin3e259_linked lin3e259_shape lin3e263_age lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e313_peel lin3e34_tr lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_gate lin3e258_forecast lin3e257_free lin3e263_age lin3e259_linked lin3e259_shape lin3e258_scale lin3e257_counts lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e313_peel.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint transmit h (D:nat->ldat) z Q r : Prop :=
 match h with
 | 0 => fullAt Q=false
 | S j => fullAt Q=true /\ lost z<=Q/4 /\ due_here (D 0) z Q r /\
          transmit j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Fixpoint target h (D:nat->ldat) z Q r : ldat * Z * nat :=
 match h with
 | 0 => (D 0,r,countAt (source z) Q)
 | S j => target j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Definition within (x:ldat*Z*nat) :=
 let '(d,r,n):=x in (outR d r n<=dM d)%Z.
Definition witnessed (x:ldat*Z*nat) (ss:list lst) h :=
 let '(d,r,n):=x in
 LvD d /\ exists st, nth_error ss h=Some st /\ InvLd d st /\
 Firstd d r (rsOf st) /\ length (rsOf st)=n.
Local Opaque next_cash due_here within canPay lin3e288_class.regular.
Theorem column h (D:nat->ldat) ds e st t z Q r top :
 let rows:=D 0::row_tail (S h) D ++ ds in
 let x:=target h D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform (S h) D -> transmit h D z Q r ->
 witnessed x (st::t) h /\ (canPay rows e z Q r top <-> within x).
Proof.
 revert D st t z Q r. induction h as [|h IH];intros D st t z Q r rows x L K T R X G U;
 destruct t as [|hi t];[destruct X as [_ X];contradiction| |destruct X as [_ X];contradiction|];
 destruct (G 0 (Nat.lt_0_succ _)) as [W F].
 - pose proof (peel_payment (D 0) (D 1) ds e st hi t z Q r top L K T R X W F) as P.
   change (fullAt Q=false) in U. cbv zeta in P. rewrite U in P.
   split.
   + split;[exact (proj1 L)|]. exists st. refine (conj eq_refl (conj (proj1 T) (conj R _))).
     rewrite <-marker_brief. exact (proj2 (proj2 (proj1 X))).
   + split;[intro A;exact (proj1 (proj1 P A))|intro A;exact (proj2 P (conj A I))].
 - set (D':=fun i=>D (S i)).
   pose proof (peel_payment (D 0) (D 1) (row_tail (S h) D' ++ ds) e st hi t z Q r top
      L K T R X W F) as P.
   destruct U as (Full & Age & M & U). cbv zeta in P. rewrite Full in P.
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C N]. rewrite marker_brief in N. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,N in E.
   assert (J:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-J in Init.
   destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
     (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
     (initial_first _ _ _ _ _ Ch Init) (proj2 X)
     (fun i H=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H)) U) as [A B].
   split.
   + change (witnessed x (hi::t) h) in A. destruct x as [[d a] n]. exact A.
   + split.
     * intro H. exact (proj1 B (proj2 (proj2 (proj1 P H)))).
     * intro H. exact (proj2 P (conj M (conj Age (proj2 B H)))).
Qed.

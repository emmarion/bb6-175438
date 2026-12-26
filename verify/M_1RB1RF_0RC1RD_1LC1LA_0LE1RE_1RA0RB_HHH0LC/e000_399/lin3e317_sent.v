From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_counts lin3e257_free lin3e258_forecast lin3e259_shape lin3e283_scheme lin3e258_scale lin3e259_linked lin3e263_rule lin3e283_age lin3e313_peel lin3e314_clock lin3e287_test lin3e288_table lin3e283_test.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Fixpoint sent h (D:nat->ldat) z Q r : Prop :=
 match h with
 | 0 => True
 | S j => fullAt Q=true /\ lost z<=Q/4 /\ due_here (D 0) z Q r /\
          sent j (fun i=>D (S i)) (over z) (age z Q) (next_cash (D 0) z Q r)
 end.
Local Opaque next_cash due_here canPay small_here.
Theorem sends n (D:nat->ldat) e st t z Q r top :
 let rows:=D 0::row_tail n D in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform n D -> internal n z Q -> ~canPay rows e z Q r top ->
 sent (reject_height n D z Q r) D z Q r.
Proof.
 revert D st t z Q r. induction n as [|n IH];intros D st t z Q r rows L K T R X G W No.
 - exact I.
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct (G 0 (Nat.lt_0_succ _)) as [V F].
   cbn [reject_height]. destruct (small_here (D 0) z Q r) eqn:A;[|exact I].
   apply small_iff in A.
   pose proof (peel_payment (D 0) (D 1) (row_tail n D') e st hi t z Q r top L K T R X V F) as P.
   cbv zeta in P. destruct (fullAt Q) eqn:B;[|exact (False_rect _ (No (proj2 P (conj A I))))].
   destruct (W B) as [Age J].
   pose proof (proj1 (proj2 L)) as Ch.
   destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
   pose proof (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) R) as E.
   destruct (proj2 (proj1 X)) as [C N]. rewrite marker_brief in N. rewrite brief_phase in C.
   cbv zeta in E. rewrite C,N in E.
   assert (Eq:next_cash (D 0) z Q r=u) by exact (proj2 E).
   rewrite <-Eq in Init.
   exact (conj B (conj Age (conj A
      (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r)
       (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
       (initial_first _ _ _ _ _ Ch Init) (proj2 X)
       (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) J
       (fun Y=>No (proj2 P (conj A (conj Age Y)))))))).
Qed.

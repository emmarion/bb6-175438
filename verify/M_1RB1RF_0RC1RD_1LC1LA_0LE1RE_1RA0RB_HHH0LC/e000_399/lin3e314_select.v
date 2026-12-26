From L3 Require lin3e258_forecast lin3e258_scale lin3e259_shape lin3e263_rule lin3e263_scheme lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table lin3e313_column lin3e313_entry lin3e313_peel lin3e314_clock lin3e314_here lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e258_forecast lin3e259_shape lin3e258_scale lin3e263_scheme lin3e263_rule lin3e283_age lin3e283_scheme lin3e283_test lin3e287_test lin3e288_table.
Import ListNotations.
From L3 Require Import lin3e313_peel lin3e313_column lin3e313_entry lin3e314_here lin3e314_clock.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque small_here entered next_cash target located lin3e273_local.payable.
Theorem locate n (D:nat->ldat) e st t z Q r top Rt c :
 let ds:=row_tail n D in let rows:=D 0::ds in
 let h:=reject_height n D z Q r in
 TowD rows -> fixedClass (D 0) -> TInv rows (st::t) ->
 Firstd (D 0) r (rsOf st) -> scheduled rows (st::t) z Q top ->
 uniform n D -> internal n z Q -> entered (D 0) ds st t r Rt c ->
 ~canPay rows e z Q r top ->
 h<=n /\ located (target h D z Q r) h rows (st::t) Rt c.
Proof.
 revert D st t z Q r c. induction n as [|n IH];intros D st t z Q r c ds rows h L K T R X G W Start No.
 - split;[exact (le_n _)|]. refine (here (D 0) ds st t z Q r Rt c
    (proj1 L) (proj1 T) R (proj1 X) Start _).
   destruct X as [B [_ <-]]. change (fullAt Q=false) in W. intro Small.
   apply No. cbn [rows ds row_tail canPay valueAt]. rewrite W. split;[|exact I].
   destruct B as [_ [C M]]. rewrite brief_phase in C. rewrite marker_brief in M.
   unfold fullAt in W. apply Nat.eqb_neq in W. rewrite <-C in W.
   unfold due_here in Small. rewrite <-M in Small.
   destruct st as [[[rs H] [g|]] [gf|]];[exact (False_rect _ (W eq_refl))|..];
     exact (conj Small I).
 - destruct t as [|hi t];[destruct X as [_ X];contradiction|].
   set (D':=fun i=>D (S i)).
   destruct (G 0 (Nat.lt_0_succ _)) as [V F].
   unfold h. cbn [reject_height]. destruct (small_here (D 0) z Q r) eqn:A.
   + apply small_iff in A.
     pose proof (peel_payment (D 0) (D 1) (row_tail n D') e st hi t z Q r top L K T R X V F) as P.
     cbv zeta in P. destruct (fullAt Q) eqn:B;[|exact (False_rect _ (No (proj2 P (conj A I))))].
     destruct (W B) as [Age J].
     destruct (enter_next (D 0) (D 1) (row_tail n D') st hi t z Q r top Rt c
        L K T R X V F B A Start) as [H [mid [Path Enter]]].
     pose proof (proj1 (proj2 L)) as Ch.
     destruct (IH D' hi t (over z) (age z Q) (next_cash (D 0) z Q r) mid
       (proj2 (proj2 L)) (proj2 (proj2 (proj2 Ch))) (proj2 (proj2 T))
       H (proj2 X) (fun i H0=>G (S i) (proj1 (Nat.succ_lt_mono _ _) H0)) J Enter
       (fun Y=>No (proj2 P (conj A (conj Age Y))))) as [Bound Result].
     exact (conj (le_n_S _ _ Bound) (located_up _ _ _ _ Rt c mid (D 0) st Path Result)).
   + split;[exact (Nat.le_0_l _)|]. refine (here (D 0) ds st (hi::t) z Q r Rt c
       (proj1 L) (proj1 T) R (proj1 X) Start _).
     intro B. apply small_iff in B. congruence.
Qed.

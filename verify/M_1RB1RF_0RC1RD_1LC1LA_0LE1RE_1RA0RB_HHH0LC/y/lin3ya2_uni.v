From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3f27_link lin3y03_level lin3w54_wfast lin3w48_c_w12_level lin3xe2_test lin3xg8_reg lin3xg8_high lin3y03_num.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xe2_num lin3xe2_reg lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3ya2_uni: the row loop of the UNIFORM level tables (lin3xe2_reg.uniRowsT: every row with its own kind) in base-two logarithms, EQUAL to the old one for all arguments *)
Lemma both (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Ltac splits H := repeat lazymatch type of H with (if _ then _ else false)=true => apply both in H;destruct H as (H & ?) end.
Section Rows.
Variables (k:nat) (X:Z).
Local Notation dir j := (lin3xg8_reg.q_w48_fast_direct k X j).
Definition cutAt (T:list lent) (j:nat) (U M:Z) : bool := at_ T j (fun l=>cutL pp l U M).
Definition rowN (T:list lent) (i:nat) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => (9<=?U) &&& (if U<?M then lin3w48_c_w12_level.bigT k U &&& cutAt T (S (S i)) U M else Nat.leb 1 i &&& (U=?M) &&& at_ T (S (S i)) (fun l=>safeL pp l (U-1)))
 | OddU => lin3xg8_high.q_xe2_test_oddRowS k (dir (S (S i))) U M X | EvenU => false end.
Fixpoint upN (T:list lent) (i:nat) (M:Z) (us:list (Z*rkind)) : bool := match us with nil => true | (U,kd)::us' => rowN T i U M kd &&& upN T (S i) ((U-9)/4) us' end.
Definition thirdN (T:list lent) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => lin3w48_c_w12_level.bigT k U &&& cutAt T 1 U M | OddU => lin3xg8_high.q_xe2_test_oddRowS k (dir 1%nat) U M X | EvenU => at_ T 1 (fun l=>evenRowL pp k l U M) end.
Definition twoN (T:list lent) (F U:Z) (kd:twoKind) : bool := match kd with
 | TwoPaid => lin3w48_c_w12_level.bigT k U &&& cutAt T 0 U (F+1) | TwoOdd => lin3xg8_reg.q_y03_level_oddF k X F U | TwoEven => at_ T 0 (fun l=>evenRowL pp k l U (F+1)) end.
Section Given.
Variables (n n':nat).
Hypothesis O : okL k X=true.
Local Notation T0 := (ltv k X n).
Local Notation e j := (getE k X (table k X n') j).
Lemma at_d (f:lent->bool) (P:bool) j : (forall l,good pp (direct k X j) l -> 0<=X -> f l=true -> P=true) -> at_ T0 j f=true -> P=true.
Proof.
 intros H A. unfold at_ in A. destruct (nth_error T0 j) as [l|] eqn:N;[|discriminate A]. destruct (okL_ok k X O) as (X0 & PU & PL). exact (H l (ltv_good k X n j l X0 PU PL N) X0 A).
Qed.
Lemma cut_a j U M : cutAt T0 j U M=true -> cutE (e j) U M X=true.
Proof. rewrite get_eq. apply at_d. intros l G X0 F. exact (cut_l pp pp_low pp_high _ _ X G X0 _ _ F). Qed.
Lemma row_a i U M kd : rowN T0 i U M kd=true -> rowT k X i U M kd (e (S (S i)))=true.
Proof.
 destruct kd;cbn [rowN rowT];[|rewrite lin3xg8_high.q_xe2_test_oddRowS_ok,lin3xg8_reg.q_w48_fast_direct_ok,get_eq;auto|auto].
 intro H. apply both in H. destruct H as (-> & H). destruct (U<?M).
 - apply both in H. destruct H as (H1 & H2). rewrite (cut_a _ _ _ H2). rewrite H1. reflexivity.
 - splits H. rewrite H. repeat match goal with E:(U=?M)=true |- _ => rewrite E;clear E end.
   match goal with E:at_ _ _ _=true |- _ => revert E end. rewrite get_eq. apply at_d. intros l G X0 F. rewrite (safe_l pp pp_low pp_high _ _ G X X0 _ F). reflexivity.
Qed.
Lemma up_a : forall us i M,upN T0 i M us=true -> upT k X (getE k X (table k X n')) i M us=true.
Proof. induction us as [|(U,kd) us IH];intros i M H;[reflexivity|]. cbn [upN upT] in *. apply both in H. destruct H as (A & B). rewrite (row_a _ _ _ _ A). exact (IH _ _ B). Qed.
Lemma third_a U M kd : thirdN T0 U M kd=true -> thirdT k X U M kd (e 1%nat)=true.
Proof.
 destruct kd;cbn [thirdN thirdT];[|rewrite lin3xg8_high.q_xe2_test_oddRowS_ok,lin3xg8_reg.q_w48_fast_direct_ok,get_eq;auto|].
 - intro H. apply both in H. destruct H as (H1 & H2). rewrite (cut_a _ _ _ H2). rewrite H1. reflexivity.
 - rewrite get_eq. apply at_d. intros l G X0 F. exact (evenRow_l pp pp_low pp_high _ _ X G X0 _ _ _ F).
Qed.
Lemma two_a F U kd : twoN T0 F U kd=true -> twoT k X F U kd (e 0%nat)=true.
Proof.
 destruct kd;cbn [twoN twoT];[|rewrite lin3xg8_reg.q_y03_level_oddF_ok;auto|].
 - intro H. apply both in H. destruct H as (H1 & H2). rewrite H1. exact (cut_a _ _ _ H2).
 - rewrite get_eq. apply at_d. intros l G X0 F0. exact (evenRow_l pp pp_low pp_high _ _ X G X0 _ _ _ F0).
Qed.
End Given.
End Rows.
Definition uniRowsL (k z:nat) (r:UniLevel) : bool :=
 let X:=lin3y03_num.scaleT k in okL k X &&& (let F:=(uC r-12)/4 in let T:=ltv k X (S z) in let U2:=fst (uTwo r) in let k2:=snd (uTwo r) in
 match uRows r with nil => false | (U3,k3)::us =>
  let M4:=(U3-9)/4 in let vs:=fill (S z) M4 us in let M3:=(U2-9)/4 in let f2:=twoFront k2 U2 in let f3:=nextF f2 U3 M3 k3 in
  (9<=?U2) &&& twoN k X T F U2 k2 &&& thirdN k X T U3 M3 k3 &&& endT f3 (upF f3 M4 vs) &&& upN k X T 0 M4 vs end).
Lemma uni_l k z r : uniRowsL k z r=true -> uniRowsT k z r=true.
Proof.
 unfold uniRowsL,uniRowsT. cbv zeta. intro H. apply both in H. destruct H as (O & H). destruct (uRows r) as [|(U3,k3) us];[exact H|]. splits H.
 rewrite H. repeat match goal with
  | E:twoN _ _ _ _ _ _=true |- _ => rewrite (two_a k _ (S z) (3+z) O _ _ _ E);clear E | E:thirdN _ _ _ _ _ _=true |- _ => rewrite (third_a k _ (S z) (3+z) O _ _ _ E);clear E
  | E:upN _ _ _ _ _ _=true |- _ => rewrite (up_a k _ (S z) (3+z) O _ _ _ E);clear E | E:endT _ _=true |- _ => rewrite E;clear E end. reflexivity.
Qed.
Definition uniRowsN (k z:nat) (r:UniLevel) : bool := if uniRowsL k z r then true else lin3xg8_high.q_xe2_reg_uniRowsT k z r.
Theorem uniRowsN_ok k z r : uniRowsN k z r=uniRowsT k z r. Proof. unfold uniRowsN. rewrite lin3xg8_high.q_xe2_reg_uniRowsT_ok. exact (keep _ _ (uni_l k z r)). Qed.

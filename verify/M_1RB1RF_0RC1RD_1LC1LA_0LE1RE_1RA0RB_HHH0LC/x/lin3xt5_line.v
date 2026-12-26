From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3y01h_cap lin3xf2_num lin3ex6u_fast lin3ex6u_base lin3xe5_num lin3xg2_dates lin3y01g_cap lin3xg8_line.
From L3 Require Import lin3ex6u_base lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3xt5_line: the row functions of the LINE checkers (lin3ex6u_fast.numsF, lin3xe5_num.numsF1, lin3xg2_dates.numsDF; lin3xk4_wide.numsKF is in lin3ya2_numsk) in logarithms, each EQUAL to the old one for all arguments. *)
Ltac parts := repeat match goal with T:(if ?a then ?b else false)=true |- _ => apply both in T;let T1:=fresh "T" in let T2:=fresh "T" in destruct T as (T1 & T2) end.
Ltac put := repeat match goal with T:?x=true |- context[?x] => rewrite T end.
Section Lines.
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Hypothesis p_high : p<=1022.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Variable T0 : list lent.
Hypothesis LT : forall j l,0<=X -> pos (kU ka 0) -> pos (kL ka 0) -> nth_error T0 j=Some l -> good p (direct ka X j) l.
Local Notation tb := (table ka X (S (S M))).
Definition two_ (j:nat) (f:lent->lent->bool) : bool := match nth_error T0 j,nth_error T0 (S j) with Some a,Some b => f a b | _,_ => false end.
Definition cornsL : bool := lin3y01g_cap.allZ (fun j=>two_ (S j) (fun l l2=>cornL p (S j) l l2 (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X)) (List.seq 0 M).
Definition cuts1 : bool := lin3y01g_cap.allZ (fun j=>at_ T0 (S j) (fun l=>cutLL p l (tz D j) (mz hx D j-1))) (List.seq 0 (S c)).
Definition cuts2 : bool := lin3y01g_cap.allZ (fun j=>at_ T0 (S j) (fun l=>cutL2 p l (tz D j) (mz hx D j-1))) (List.seq 0 (S c)).
Definition tights : bool := lin3y01g_cap.allZ (fun j=>at_ T0 (S j) (fun l=>tightL p l (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j))) (List.seq 0 (S M)).
Definition numsL2 : bool := okL ka X &&&
 (at_ T0 0 (fun l=>tightL p l (8+4*hx+qx) (5+2*hx)) &&& at_ T0 1 (fun l=>tightL p l (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0)) &&& cornsL &&&
  at_ T0 0 (fun l=>cutL2 p l (9+4*hx+qx) m) &&& cuts2).
Definition numsL1 : bool := okL ka X &&&
 (at_ T0 0 (fun l=>tightL p l (8+4*hx+qx) (5+2*hx)) &&& at_ T0 1 (fun l=>tightL p l (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0)) &&& cornsL &&&
  at_ T0 0 (fun l=>cutLL p l (9+4*hx+qx) m) &&& cuts1).
Definition cutsD : bool := lin3y01g_cap.allZ (fun j=>if lin3xf2_num.kindZ hx D j then at_ T0 (S j) (fun l=>cutLL p l (tz D j) (mz hx D j-1)) else true) (List.seq 0 (S c)).
Definition numsDL : bool := okL ka X &&&
 (at_ T0 0 (fun l=>tightL p l (8+4*hx+qx) (5+2*hx)) &&& at_ T0 1 (fun l=>tightL p l (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0)) &&& cornsL &&&
  at_ T0 0 (fun l=>cutLL p l (9+4*hx+qx) m) &&& cutsD).
Section Given.
Hypothesis O : okL ka X=true.
Let X0 := proj1 (okL_ok ka X O).
Let PU := proj1 (proj2 (okL_ok ka X O)).
Let PL := proj2 (proj2 (okL_ok ka X O)).
Lemma at_g j f : at_ T0 j f=true -> exists l,good p (getE ka X tb j) l /\ f l=true.
Proof. intro H. unfold at_ in H. destruct (nth_error T0 j) as [l|] eqn:N;[|discriminate H]. exists l. rewrite get_eq. exact (conj (LT j l X0 PU PL N) H). Qed.
Lemma tight_g j U I : at_ T0 j (fun l=>tightL p l U I)=true -> lin3ex6u_fast.tightE (getE ka X tb j) U I X=true.
Proof. intro H. destruct (at_g j _ H) as (l & G & R). exact (tight_l p p_low0 p_high _ _ G X X0 _ _ R). Qed.
Lemma cut1_g j u mu : at_ T0 j (fun l=>cutLL p l u mu)=true -> lin3xe5_num.cutF1 X (getE ka X tb j) u mu=true.
Proof. intro H. destruct (at_g j _ H) as (l & G & R). exact (cutLL_l p p_low0 p_high _ _ X G X0 _ _ R). Qed.
Lemma cut2_g j u mu : at_ T0 j (fun l=>cutL2 p l u mu)=true -> lin3ex6u_fast.cutF X (getE ka X tb j) u mu=true.
Proof. intro H. destruct (at_g j _ H) as (l & G & R). exact (cutL2_l p p_low0 p_high _ _ X G X0 _ _ R). Qed.
Lemma corns_g : cornsL=true -> lin3y01g_cap.allZ (fun j=>lin3ex6u_fast.cornE (S j) (getE ka X tb (S j)) (getE ka X tb (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M)=true.
Proof.
 unfold cornsL. apply allZ_imp. intros j H. unfold two_ in H. destruct (nth_error T0 (S j)) as [a|] eqn:N1;[|discriminate H]. destruct (nth_error T0 (S (S j))) as [b|] eqn:N2;[|discriminate H].
 rewrite !get_eq. exact (corn_l p p_low0 p_high _ _ _ _ _ X _ _ (LT _ _ X0 PU PL N1) (LT _ _ X0 PU PL N2) X0 H).
Qed.
Lemma cuts_g : cutsD=true -> lin3y01g_cap.allZ (fun j=>if lin3xf2_num.kindZ hx D j then lin3xe5_num.cutF1 X (getE ka X tb (S j)) (tz D j) (mz hx D j-1) else true) (List.seq 0 (S c))=true.
Proof. unfold cutsD. apply allZ_imp. intros j H. destruct (lin3xf2_num.kindZ hx D j);[|reflexivity]. exact (cut1_g _ _ _ H). Qed.
Lemma cuts1_g : cuts1=true -> lin3y01g_cap.allZ (fun j=>lin3xe5_num.cutF1 X (getE ka X tb (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c))=true.
Proof. unfold cuts1. apply allZ_imp. intros j H. exact (cut1_g _ _ _ H). Qed.
Lemma cuts2_g : cuts2=true -> lin3y01g_cap.allZ (fun j=>lin3ex6u_fast.cutF X (getE ka X tb (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c))=true.
Proof. unfold cuts2. apply allZ_imp. intros j H. exact (cut2_g _ _ _ H). Qed.
Lemma tights_g : tights=true -> lin3y01g_cap.allZ (fun j=>lin3ex6u_fast.tightE (getE ka X tb (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M))=true.
Proof. unfold tights. apply allZ_imp. intros j H. exact (tight_g _ _ _ H). Qed.
End Given.
Ltac go := let H:=fresh in intro H;apply both in H;let O:=fresh "O" in destruct H as (O & H);cbv zeta;parts;
 repeat match goal with T:at_ _ _ (fun l=>tightL _ l _ _)=true |- _ => apply (tight_g O) in T | T:at_ _ _ (fun l=>cutLL _ l _ _)=true |- _ => apply (cut1_g O) in T
  | T:at_ _ _ (fun l=>cutL2 _ l _ _)=true |- _ => apply (cut2_g O) in T | T:cornsL=true |- _ => apply (corns_g O) in T | T:cutsD=true |- _ => apply (cuts_g O) in T
  | T:cuts1=true |- _ => apply (cuts1_g O) in T | T:cuts2=true |- _ => apply (cuts2_g O) in T | T:tights=true |- _ => apply (tights_g O) in T end.
Lemma nums2_l : numsL2=true -> lin3ex6u_fast.numsF ka M c X m hx qx D=true.
Proof. unfold numsL2,lin3ex6u_fast.numsF. change @lin3y01h_cap.allZ with @lin3y01g_cap.allZ. go. put. reflexivity. Qed.
Lemma nums1_l : numsL1=true -> lin3xe5_num.numsF1 ka M c X m hx qx D=true.
Proof. unfold numsL1,lin3xe5_num.numsF1. change @lin3y01h_cap.allZ with @lin3y01g_cap.allZ. go. put. reflexivity. Qed.
Lemma numsD_l : numsDL=true -> lin3xg2_dates.numsDF ka M c X m hx qx D=true.
Proof. unfold numsDL,lin3xg2_dates.numsDF. change @lin3y01h_cap.allZ with @lin3y01g_cap.allZ. go. put. reflexivity. Qed.
End Lines.
Definition ltv (k:nat) (X:Z) (n:nat) : list lent := ltab pp a1v m1v b1v n1v m2v n2v k X n.
Lemma ltv_good k X n j l : 0<=X -> pos (kU k 0) -> pos (kL k 0) -> nth_error (ltv k X n) j=Some l -> good pp (direct k X j) l.
Proof. exact (ltab_good pp pp_low pp_high _ _ _ _ _ _ A1 M1 B1 N1 M2 N2 S1 S2 S3 k X n j l). Qed.
Section Eq.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition numsN : bool := let T:=ltv ka X M in if numsL2 pp ka M c X m hx qx D T then true else lin3xg8_line.q_ex6u_fast_numsF ka M c X m hx qx D.
Theorem numsN_ok : numsN=lin3ex6u_fast.numsF ka M c X m hx qx D.
Proof. unfold numsN. cbv zeta. rewrite lin3xg8_line.q_ex6u_fast_numsF_ok. apply keep. exact (nums2_l pp pp_low pp_high ka M c X m hx qx D (ltv ka X M) (fun j l=>ltv_good ka X M j l)). Qed.
Definition numsN1 : bool := let T:=ltv ka X M in if numsL1 pp ka M c X m hx qx D T then true else lin3xg8_line.q_xe5_num_numsF1 ka M c X m hx qx D.
Theorem numsN1_ok : numsN1=lin3xe5_num.numsF1 ka M c X m hx qx D.
Proof. unfold numsN1. cbv zeta. rewrite lin3xg8_line.q_xe5_num_numsF1_ok. apply keep. exact (nums1_l pp pp_low pp_high ka M c X m hx qx D (ltv ka X M) (fun j l=>ltv_good ka X M j l)). Qed.
Definition numsDN : bool := let T:=ltv ka X M in if numsDL pp ka M c X m hx qx D T then true else lin3xg8_line.q_xg2_dates_numsDF ka M c X m hx qx D.
Theorem numsDN_ok : numsDN=lin3xg2_dates.numsDF ka M c X m hx qx D.
Proof. unfold numsDN. cbv zeta. rewrite lin3xg8_line.q_xg2_dates_numsDF_ok. apply keep. exact (numsD_l pp pp_low pp_high ka M c X m hx qx D (ltv ka X M) (fun j l=>ltv_good ka X M j l)). Qed.
End Eq.

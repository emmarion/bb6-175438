From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3y01g_cap lin3xf2_num lin3ex6u_fast lin3ex6u_base lin3xe5_num lin3xg2_dates lin3xg3_num lin3xf4_num lin3xf4_cap lin3w48_linefast lin3w48_c_y01h_level lin3w48_c_y01g_fast.
From L3 Require lin3xg8_line lin3xg8_more.
From L3 Require Import lin3ex6u_base lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3ya2_line0: the row loops of the LINE checkers that lin3xt5_line left at the old cost (row three asked twice, row two spent / crossed / leaned), in base-two logarithms;
   and the plain forms (without the table of entries) of all of them.  Each is EQUAL to the old one for all arguments. *)
Lemma both (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Ltac splits H := repeat lazymatch type of H with (if _ then _ else false)=true => apply both in H;destruct H as (H & ?) end.
Section Loops.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Local Notation T0 := (ltv ka X M).
Local Notation ent j := (getE ka X (table ka X (S (S M))) j).
Definition LT j l := ltv_good ka X M j l.
(* the common rows, `two` = whatever is asked of row two, `top` = whatever is asked of row three *)
Definition around (T:list lent) (top two cuts:bool) : bool := okL ka X &&& (at_ T 0 (fun l=>tightL pp l (8+4*hx+qx) (5+2*hx)) &&& top &&& cornsL pp M X D T &&& two &&& cuts).
Definition topL (T:list lent) : bool := at_ T 1 (fun l=>tightL pp l (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0)).
Definition topL3 (T:list lent) : bool := let u:=8+4*hzOf D 0+qzOf D 0 in if topL T then true else at_ T 1 (fun l=>tightL pp l u (u/2)).
Lemma around_ok (top two c1 top' two' c1':bool) : around T0 top two c1=true ->
 (okL ka X=true -> top=true -> top'=true) -> (okL ka X=true -> two=true -> two'=true) -> (okL ka X=true -> c1=true -> c1'=true) ->
 (lin3ex6u_fast.tightE (ent 0) (8+4*hx+qx) (5+2*hx) X &&& top' &&&
  lin3y01g_cap.allZ (fun j=>lin3ex6u_fast.cornE (S j) (ent (S j)) (ent (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) &&& two' &&& c1')=true.
Proof.
 unfold around. intros H A B C. apply both in H. destruct H as (O & H). splits H.
 rewrite (tight_g pp pp_low pp_high ka M X T0 LT O _ _ _ H),(A O),(B O),(C O) by assumption.
 rewrite (corns_g pp pp_low pp_high ka M X D T0 LT O) by assumption. reflexivity.
Qed.
Lemma top_ok : okL ka X=true -> topL T0=true -> lin3ex6u_fast.tightE (ent 1) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X=true.
Proof. intros O H. exact (tight_g pp pp_low pp_high ka M X T0 LT O _ _ _ H). Qed.
Lemma top3_ok : okL ka X=true -> topL3 T0=true -> lin3xg3_num.topF3 X D (ent 1)=true.
Proof.
 intros O H. unfold topL3 in H. unfold lin3xg3_num.topF3. cbv zeta in *. destruct (topL T0) eqn:A;[rewrite (top_ok O A);reflexivity|].
 rewrite (tight_g pp pp_low pp_high ka M X T0 LT O _ _ _ H). destruct (lin3ex6u_fast.tightE (ent 1) _ _ X);reflexivity.
Qed.
Lemma c1_ok : okL ka X=true -> cuts1 pp c hx D T0=true -> lin3y01g_cap.allZ (fun j=>lin3xe5_num.cutF1 X (ent (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c))=true.
Proof. intros O H. exact (cuts1_g pp pp_low pp_high ka M c X hx D T0 LT O H). Qed.
Lemma c2_ok : okL ka X=true -> cuts2 pp c hx D T0=true -> lin3y01g_cap.allZ (fun j=>lin3ex6u_fast.cutF X (ent (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c))=true.
Proof. intros O H. exact (cuts2_g pp pp_low pp_high ka M c X hx D T0 LT O H). Qed.
Lemma cut0 u mu : okL ka X=true -> at_ T0 0 (fun l=>cutLL pp l u mu)=true -> lin3xe5_num.cutT1 ka X 0 u mu=true.
Proof. intros O H. rewrite <-lin3xe5_num.cut_l1,<-(get_eq ka X (S (S M))). exact (cut1_g pp pp_low pp_high ka M X T0 LT O _ _ _ H). Qed.
Lemma one0 (f:lent->bool) (P:bool) : okL ka X=true -> (forall l,good pp (direct ka X 0) l -> 0<=X -> f l=true -> P=true) -> at_ T0 0 f=true -> P=true.
Proof. intros O H A. destruct (at_g pp ka M X T0 LT O 0 f A) as (l & G & F). rewrite get_eq in G. exact (H l G (proj1 (okL_ok ka X O)) F). Qed.
Lemma high0 u i : okL ka X=true -> at_ T0 0 (fun l=>highLL pp l u i)=true -> lin3w48_c_y01g_fast.highLZ ka 0 u i X=true.
Proof. intro O. apply (one0 _ _ O). intros l G X0 F. rewrite <-lin3ex6u_fast.high_l. exact (highL_l pp pp_low pp_high _ _ G X X0 _ _ F). Qed.
Lemma zero0 u : okL ka X=true -> at_ T0 0 (fun l=>zeroLL pp l u)=true -> lin3w48_c_y01g_fast.zeroLZ ka 0 u X=true.
Proof. intro O. apply (one0 _ _ O). intros l G X0 F. rewrite <-lin3ex6u_fast.zero_l. exact (zeroL_l pp pp_low pp_high _ _ G X X0 _ F). Qed.
(* row three asked twice: lin3xg3_num.numsF3 *)
Definition nums3L : bool := let T:=T0 in around T (topL3 T) (at_ T 0 (fun l=>cutLL pp l (9+4*hx+qx) m)) (cuts1 pp c hx D T).
Lemma nums3_l : nums3L=true -> lin3xg3_num.numsF3 ka M c X m hx qx D=true.
Proof. intro H. refine (around_ok _ _ _ _ _ _ H top3_ok _ c1_ok). intros O K. exact (cut1_g pp pp_low pp_high ka M X T0 LT O _ _ _ K). Qed.
(* row two spent at u, paid at u+1: lin3xf4_num.numsFU *)
Definition spentN (T:list lent) (u q mu:Z) : bool := at_ T 0 (fun l=>cutLL pp l (u+1) mu) &&& lin3xg8_more.q_xf4_cap_underGZ ka 0 u (u/2) X &&& (0<=?u) &&& (q=?1) &&& (u+1<?mu).
Lemma spent_ok u q mu : okL ka X=true -> spentN T0 u q mu=true -> lin3xf4_num.spentT ka X u q mu=true.
Proof. intros O H. unfold spentN in H. unfold lin3xf4_num.spentT. rewrite lin3xg8_more.q_xf4_cap_underGZ_ok in H. splits H. rewrite (cut0 _ _ O H). repeat match goal with E:_=true |- _ => rewrite E end. reflexivity. Qed.
Definition numsUL : bool := let T:=T0 in around T (topL T) (spentN T (9+4*hx+qx) qx m) (cuts1 pp c hx D T).
Lemma numsU_l : numsUL=true -> lin3xf4_num.numsFU ka M c X m hx qx D=true.
Proof. intro H. exact (around_ok _ _ _ _ _ _ H top_ok (spent_ok _ _ _) c1_ok). Qed.
(* row two crossed: numsXF of lin3xf3_level and of lin3xb7_level *)
Definition nums3N : bool := if nums3L then true else lin3xg8_more.q_xg3_num_numsF3 ka M c X m hx qx D.
Theorem nums3N_ok : nums3N=lin3xg3_num.numsF3 ka M c X m hx qx D. Proof. unfold nums3N. rewrite lin3xg8_more.q_xg3_num_numsF3_ok. exact (keep _ _ nums3_l). Qed.
Theorem nums3N_s : nums3N=lin3xg3_num.numsT3 ka M c X m hx qx D. Proof. rewrite nums3N_ok. apply lin3xg3_num.nums_l3. Qed.
Definition numsUN : bool := if numsUL then true else lin3xg8_more.q_xf4_num_numsFU ka M c X m hx qx D.
Theorem numsUN_ok : numsUN=lin3xf4_num.numsFU ka M c X m hx qx D. Proof. unfold numsUN. rewrite lin3xg8_more.q_xf4_num_numsFU_ok. exact (keep _ _ numsU_l). Qed.
Theorem numsUN_s : numsUN=lin3xf4_num.numsTU ka M c X m hx qx D. Proof. rewrite numsUN_ok. apply lin3xf4_num.nums_lU. Qed.
Theorem numsN_s : numsN ka M c X m hx qx D=lin3ex6u_base.numsT ka M c X m hx qx D. Proof. rewrite numsN_ok. apply lin3ex6u_fast.nums_l. Qed.
Theorem numsN1_s : numsN1 ka M c X m hx qx D=lin3xe5_num.numsT1 ka M c X m hx qx D. Proof. rewrite numsN1_ok. apply lin3xe5_num.nums_l1. Qed.
Theorem numsDN_s : numsDN ka M c X m hx qx D=lin3xg2_dates.numsD ka M c X m hx qx D. Proof. rewrite numsDN_ok. apply lin3xg2_dates.nums_eqD. Qed.
Theorem numsN_f0 : numsN ka M c X m hx qx D=lin3w48_linefast.numsF ka M c X m hx qx D. Proof. rewrite numsN_ok. reflexivity. Qed.
Theorem numsN_0 : numsN ka M c X m hx qx D=lin3w48_c_y01h_level.numsT ka M c X m hx qx D. Proof. rewrite numsN_f0. apply lin3w48_linefast.nums_l. Qed.
End Loops.

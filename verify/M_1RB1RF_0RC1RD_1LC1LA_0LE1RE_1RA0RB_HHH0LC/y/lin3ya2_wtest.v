(* lin3ya2_wtest, by hand (stage lin3ya2, B2): THE FAST ROW TEST OF THE BASE, in logarithms at the width of the base.  An entry is `option lent` (brackets of the logarithms, None: no answer); a test answers true only if the test of the base on the same entry does (rel).
   l_T is the text of the base's T with entries, table and number tests replaced; mono proves l_T=true -> T=true by walking down the two texts together.  No fallback here: lin3ya2_wrows puts it on whole row lists, `if l_T then true else (products)`, so that equality holds for all arguments. *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3w08_pow lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast lin3w48_c_w12_level lin3y01g_cap lin3y01h_cap lin3ya0_z_w54_wfast lin3ya0_z_y03_level lin3ya0_z_xe6_ap lin3ya0_z_xe6_odd lin3ya0_z_xe2_test lin3ya0_z_xe2_num lin3ya0_z_xe2_reg lin3ya3_z_xt3_floorodd lin3ya3_z_xe2_test lin3ya3_z_xe2_num lin3ya3_z_xs4_reg lin3ya0_z_ex6u_fast lin3ya0_z_xe5_num lin3e221_loop lin3xg8_pow.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_c_w12_level lin3w48_fast lin3y03_num lin3xe2_num lin3xe2_reg lin3xs4_reg lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog lin3ya2_wrow lin3ya2_wtab lin3ya2_wbase.
Import ListNotations.
Local Open Scope Z_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation P := (2^pw).
Local Notation Q := (2^(pw-20)).
Local Notation bigT := lin3w48_c_w12_level.bigT.
Definition le : Type := option lent.
Definition onL (o:le) (f:lent->bool) : bool := match o with Some l => f l | None => false end.
Definition getL (k:nat) (X:Z) (tb:list lent) (j:nat) : le := nth_error tb j.
Definition dirL (k:nat) (X:Z) (j:nat) : le := nth_error (tabV k X (j-1)) j.
(* the number tests *)
Definition l_safeE (o:le) (H X:Z) : bool := (0<=?X) &&& onL o (fun l=>safeL pw l H).
Definition l_zeroE (o:le) (U X:Z) : bool := (0<=?X) &&& onL o (fun l=>zeroL pw l U).
Definition l_highE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>highL pw l U I).
Definition l_overE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>overL pw l U I).
Definition l_underE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>underL pw l U I).
Definition l_over3E (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>over3L pw l U I).
Definition l_tollE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>tollL pw l U I).
Definition l_over4E (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>over4L pw l U I).
Definition l_over20E (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>over20L pw l U I).
Definition l_underAE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>underAL pw l U I).
Definition l_cap5W (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>cap5L pw l U I).
Definition l_cap4W (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>cap4L pw l U I).
Definition l_tightE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>tightL pw l U I).
Definition l_highLE (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>highLL pw l U I).
Definition l_zeroLE (o:le) (U X:Z) : bool := (0<=?X) &&& onL o (fun l=>zeroLL pw l U).
Definition l_cornE (j:nat) (o o2:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>onL o2 (fun l2=>cornL pw j l l2 U I X)).
Definition l_capG3 (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>capG3L pw l U I).
Definition l_capG6 (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>capG6L pw l U I).
Definition l_underG (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>underGL pw l U I).
Definition l_bandO (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>bandOL pw l U I).
Definition l_bandU (o:le) (U I X:Z) : bool := (0<=?X) &&& onL o (fun l=>bandUL pw l U I).
(* a cut row with two long products instead of five: both dates times one logarithm; the rest are products by short or sparse numbers *)
Definition cutQ (l:lent) (U M:Z) : bool := (9<=?U) &&& (U<?M) &&&
 let PV:=P in let QV:=Q in let EV:=Er pw (Z.log2 M) in let P2:=PV*2 in let lu:=lLU l in let mz:=lin3xg8_pow.mulZ lu in let I:=U/2 in let J:=(U-1)/2 in
 let a:=mz U in let dm:=lMU l-lu-P2 in let b:=a-(lu-lLD l)*U in let dn:=lMD l-lLD l-P2 in let lhs:=PV*4+lTU l+1 in
  (c4097*QV+((a-lu+(dm*J+P2*J)+2*EV+1)+lKU l+1)+1<=?PV*10+lTD l-1) &&& (lhs<=?(b+(dn*I+P2*I)-2*EV-1)+lKL l-1) &&& (lhs<=?(b+(dn*(I-2)+P2*(I-2))-2*EV-1)+lKL l-1) &&&
  (PV*12+(mz M-lu+EV+lKU l+1)+1<=?c4095*QV+lTD l-1).
Definition l_cutE (o:le) (U M X:Z) : bool := (0<=?X) &&& onL o (fun l=>cutQ l U M).
(* THE RELATION *)
Definition rel (o:le) (e:ent) : Prop := match o with Some l => good pw e l | None => True end /\ (o=None \/ (140<=pw /\ pw+2<=baseW)).
Lemma tab_wide k X n j l : nth_error (tabV k X n) j=Some l -> 140<=pw /\ pw+2<=baseW.
Proof. unfold tabV. destruct wideB eqn:W;[|destruct j;discriminate]. intros _. unfold wideB in W. apply Z.leb_le in W. destruct (pw_range W) as (A & B & _). exact (conj A B). Qed.
Lemma rel_nth k X n j : rel (nth_error (tabV k X n) j) (direct k X j).
Proof. unfold rel. destruct (nth_error (tabV k X n) j) as [l|] eqn:N;[|auto]. split;[exact (proj1 (tabV_good k X n j l N))|]. right. exact (tab_wide _ _ _ _ _ N). Qed.
Lemma rel_get k X n n' j : rel (getL k X (tabV k X n) j) (getE k X (table k X n') j). Proof. rewrite get_eq. apply rel_nth. Qed.
Lemma rel_dir k X j : rel (dirL k X j) (direct k X j). Proof. apply rel_nth. Qed.
Ltac opn W1 W2 R l := let Hy:=fresh "Hy" in let W:=fresh "W" in let Xx:=fresh "Xx" in let e1:=fresh "e1" in intros (R & W) Hy;match type of Hy with ?t=true => let t':=eval red in t in change (t'=true) in Hy end;
 match type of Hy with (if ?x then _ else _)=true => destruct x eqn:Xx;[|discriminate Hy] end;apply Z.leb_le in Xx;
 match type of Hy with onL ?o _=true => destruct o as [l|];[|discriminate Hy] end;cbn [onL] in Hy;destruct W as [W|(W1 & W2)];[discriminate W|];revert Hy;revert Xx.
Ltac num L := let W1:=fresh "W1" in let W2:=fresh "W2" in let R:=fresh "R" in let l:=fresh "l" in opn W1 W2 R l;exact (fun x0=>L pw W1 W2 _ l R _ x0 _).
Ltac num2 L := let W1:=fresh "W1" in let W2:=fresh "W2" in let R:=fresh "R" in let l:=fresh "l" in opn W1 W2 R l;exact (fun x0=>L pw W1 W2 _ l R _ x0 _ _).
Lemma m_safeE o e H X : rel o e -> l_safeE o H X=true -> safeE e H X=true. Proof. num safe_l. Qed.
Lemma m_zeroE o e H X : rel o e -> l_zeroE o H X=true -> zeroE e H X=true. Proof. num zero_l. Qed.
Lemma m_highE o e U I X : rel o e -> l_highE o U I X=true -> highE e U I X=true. Proof. num2 high_l. Qed.
Lemma m_overE o e U I X : rel o e -> l_overE o U I X=true -> overE e U I X=true. Proof. num2 over_l. Qed.
Lemma m_underE o e U I X : rel o e -> l_underE o U I X=true -> underE e U I X=true. Proof. num2 under_l. Qed.
Lemma m_over3E o e U I X : rel o e -> l_over3E o U I X=true -> over3E e U I X=true. Proof. num2 over3_l. Qed.
Lemma m_tollE o e U I X : rel o e -> l_tollE o U I X=true -> tollE e U I X=true. Proof. num2 toll_l. Qed.
Lemma m_over4E o e U I X : rel o e -> l_over4E o U I X=true -> lin3ya0_z_xe2_test.over4E e U I X=true. Proof. num2 over4_l. Qed.
Lemma m_over20E o e U I X : rel o e -> l_over20E o U I X=true -> lin3ya3_z_xt3_floorodd.over20E e U I X=true. Proof. num2 over20_l. Qed.
Lemma m_underAE o e U I X : rel o e -> l_underAE o U I X=true -> lin3ya0_z_xe6_ap.underAE e U I X=true. Proof. num2 underA_l. Qed.
Lemma m_cap5W o e U I X : rel o e -> l_cap5W o U I X=true -> cap5W e U I X=true. Proof. num2 cap5_l. Qed.
Lemma m_cap4W o e U I X : rel o e -> l_cap4W o U I X=true -> cap4W e U I X=true. Proof. num2 cap4_l. Qed.
Lemma m_tightE o e U I X : rel o e -> l_tightE o U I X=true -> lin3ya0_z_ex6u_fast.tightE e U I X=true. Proof. num2 tight_l. Qed.
Lemma m_highLE o e U I X : rel o e -> l_highLE o U I X=true -> lin3ya0_z_ex6u_fast.highLE e U I X=true. Proof. num2 highL_l. Qed.
Lemma m_zeroLE o e U X : rel o e -> l_zeroLE o U X=true -> lin3ya0_z_ex6u_fast.zeroLE e U X=true. Proof. num zeroL_l. Qed.
Lemma m_capG3 o e U I X : rel o e -> l_capG3 o U I X=true -> capGW 3 e U I X=true. Proof. num2 capG3_l. Qed.
Lemma m_capG6 o e U I X : rel o e -> l_capG6 o U I X=true -> capGW 6 e U I X=true. Proof. num2 capG6_l. Qed.
Lemma m_underG o e U I X : rel o e -> l_underG o U I X=true -> underGW e U I X=true. Proof. num2 underG_l. Qed.
Lemma m_bandO o e U I X : rel o e -> l_bandO o U I X=true -> bandOW e U I X=true. Proof. num2 bandO_l. Qed.
Lemma m_bandU o e U I X : rel o e -> l_bandU o U I X=true -> bandUW e U I X=true. Proof. num2 bandU_l. Qed.
Lemma m_cornE j o e o2 e2 U I X : rel o e -> rel o2 e2 -> l_cornE j o o2 U I X=true -> lin3ya0_z_ex6u_fast.cornE j e e2 U I X=true.
Proof.
 intros (R & W) (R2 & _) H. unfold l_cornE in H. destruct (0<=?X) eqn:X0;[|discriminate H]. apply Z.leb_le in X0. destruct o as [l|];[|discriminate H]. destruct o2 as [l2|];[|discriminate H]. cbn [onL] in H.
 destruct W as [W|(W1 & W2)];[discriminate W|]. exact (corn_l pw W1 W2 j e l e2 l2 X U I R R2 X0 H).
Qed.
Lemma leb_to a b c d : (a<=?b)=true -> c<=a -> b<=d -> (c<=?d)=true. Proof. intros H A B. apply Z.leb_le in H. apply Z.leb_le. lia. Qed.
Lemma m_cutE o e U M X : rel o e -> l_cutE o U M X=true -> cutE e U M X=true.
Proof.
 intros (R & W) H. unfold l_cutE in H. destruct (0<=?X) eqn:X0;[|discriminate H]. apply Z.leb_le in X0. destruct o as [l|];[|discriminate H]. cbn [onL] in H. destruct W as [W|(W1 & W2)];[discriminate W|].
 unfold cutQ in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (N9 & UM). cbv zeta in T. rewrite !lin3xg8_pow.mulZ_ok in T.
 pose proof (proj1 (Z.leb_le _ _) N9) as N. pose proof (proj1 (Z.ltb_lt _ _) UM) as L.
 assert (E0:forall a,a<=M -> Er pw (Z.log2 a)<=Er pw (Z.log2 M)) by (intros a La;apply Er_mono,Z.log2_le_mono;exact La).
 pose proof (E0 (U-1) ltac:(lia)) as E1. pose proof (E0 U ltac:(lia)) as E2. pose proof (E0 (M-1) ltac:(lia)) as E3. clear E0.
 assert (D1:0<=(U-1)/2<=U-1) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]). assert (D2:4<=U/2<=U) by (split;[apply Z.div_le_lower_bound;lia|apply Z.div_le_upper_bound;lia]).
 assert (I1:inU (U-1) ((U-1)/2)=true) by (unfold inU;rewrite !(proj2 (Z.leb_le _ _)) by lia;reflexivity).
 assert (I2:inU U (U/2)=true) by (unfold inU;rewrite !(proj2 (Z.leb_le _ _)) by lia;reflexivity).
 assert (I3:inU U (U/2-2)=true) by (unfold inU;rewrite !(proj2 (Z.leb_le _ _)) by lia;reflexivity).
 assert (I4:(0<=?M-1)=true) by (apply Z.leb_le;lia).
 apply both in T. destruct T as (T & T4). apply both in T. destruct T as (T & T3). apply both in T. destruct T as (T1 & T2).
 unfold cutE. rewrite N9,UM.
 rewrite (safe_l pw W1 W2 e l R X X0 (U-1)) by (unfold safeL,gUL;rewrite I1;refine (leb_to _ _ _ _ T1 _ _);clear - E1;[ring_simplify;ring_simplify in E1|];lia).
 rewrite (high_l pw W1 W2 e l R X X0 U (U/2)) by (unfold highL,gDL;rewrite I2;refine (leb_to _ _ _ _ T2 _ _);clear - E2;[|ring_simplify;ring_simplify in E2];lia).
 rewrite (high_l pw W1 W2 e l R X X0 U (U/2-2)) by (unfold highL,gDL;rewrite I3;refine (leb_to _ _ _ _ T3 _ _);clear - E2;[|ring_simplify;ring_simplify in E2];lia).
 rewrite (zero_l pw W1 W2 e l R X X0 (M-1)) by (unfold zeroL;rewrite I4;refine (leb_to _ _ _ _ T4 _ _);clear - E3;[ring_simplify;ring_simplify in E3|];lia).
 reflexivity.
Qed.
End WidthS.
(* walking down two texts together *)
Lemma and_m (a b a' b':bool) : (a=true->a'=true) -> (b=true->b'=true) -> (if a then b else false)=true -> (if a' then b' else false)=true. Proof. intros A B H. destruct a;[|discriminate H]. rewrite (A eq_refl). exact (B H). Qed.
Lemma or_m (a b a' b':bool) : (a=true->a'=true) -> (b=true->b'=true) -> (if a then true else b)=true -> (if a' then true else b')=true. Proof. intros A B H. destruct a;[rewrite (A eq_refl);reflexivity|]. destruct a';[reflexivity|exact (B H)]. Qed.
Lemma allE_m f g l : (forall i,f i=true->g i=true) -> allE f l=true -> allE g l=true. Proof. intros H. induction l as [|i l IH];[auto|]. cbn [allE]. apply and_m;[apply H|exact IH]. Qed.
Lemma allG_m {A} (f g:A->bool) l : (forall i,f i=true->g i=true) -> lin3y01g_cap.allZ f l=true -> lin3y01g_cap.allZ g l=true. Proof. intros H. induction l as [|i l IH];[auto|]. cbn [lin3y01g_cap.allZ]. apply and_m;[apply H|exact IH]. Qed.
Lemma allH_m {A} (f g:A->bool) l : (forall i,f i=true->g i=true) -> lin3y01h_cap.allZ f l=true -> lin3y01h_cap.allZ g l=true. Proof. intros H. induction l as [|i l IH];[auto|]. cbn [lin3y01h_cap.allZ]. apply and_m;[apply H|exact IH]. Qed.
Lemma same_m (a:bool) : a=true -> a=true. Proof. auto. Qed.
Lemma false_m (P:Prop) : false=true -> P. Proof. discriminate. Qed.
Ltac rels := solve [assumption | apply rel_get | apply rel_dir | intros;apply rel_get | intros;apply rel_dir | match goal with H:_ |- _ => apply H end].
Ltac num1 := first [apply m_safeE|apply m_zeroE|apply m_highE|apply m_overE|apply m_underE|apply m_over3E|apply m_tollE|apply m_over4E|apply m_over20E|apply m_underAE|apply m_cap5W|apply m_cap4W|apply m_tightE|apply m_highLE|apply m_zeroLE|apply m_cornE|apply m_cutE
 |apply m_capG3|apply m_capG6|apply m_underG|apply m_bandO|apply m_bandU];rels.
Ltac mono t := lazymatch goal with
 | |- ?x=true -> ?x=true => exact (same_m x)
 | |- false=true -> _ => apply false_m
 | |- (if ?a then ?b else ?c)=true -> (if ?a then _ else _)=true => lazymatch type of a with bool => destruct a | _ => destruct a end;mono t
 | |- (if _ then _ else false)=true -> (if _ then _ else false)=true => apply and_m;mono t
 | |- (if _ then true else _)=true -> (if _ then true else _)=true => apply or_m;mono t
 | |- allE _ _=true -> _ => apply allE_m;intro;mono t
 | |- lin3y01g_cap.allZ _ _=true -> _ => apply allG_m;intro;mono t
 | |- lin3y01h_cap.allZ _ _=true -> _ => apply allH_m;intro;mono t
 | |- (match ?x with _=>_ end)=true -> _ => destruct x;mono t
 | |- _ => first [num1|t] end.

(* lin3ya2_wline, by hand (stage lin3ya2, B2): THE NUMBER TESTS OF A LINE'S ROWS with the logarithm test of lin3ya2_wtest, each EQUAL to the base's own for all arguments and widths.  The seven tests of the base differ in row two only (cut; one date fewer; empty; low; third row wide; spent; lean); l_nums is their common part. *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3ya0_width lin3w48_fast lin3ya0_z_w48_fast lin3y01g_cap lin3y01h_cap lin3ya0_z_ex6u_fast lin3ya0_z_xe5_num lin3ya0_z_xg2_dates lin3xf2_num lin3ya0_z_xf2_num lin3ya0_z_xf3_level lin3ya0_z_xg3_num lin3ya0_z_xf4_num lin3ya0_z_xf4_cap lin3ya0_z_xb7_cap lin3ya0_z_xk4_wide lin3ya0_z_xk4_fast lin3ya0_z_xk6_cap lin3ya0_z_xk6_num lin3ya0_z_xk6_fast lin3ya0_z_xg8_reg lin3ya0_z_xg8_line lin3ya0_z_xg8_more lin3ya0_z_xh0_fastgen lin3ya0_z_w48_c_y01g_fast.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3ex6u_base lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wrow lin3ya2_wbase lin3ya2_wtest lin3ya2_wrows.
Import ListNotations.
Local Open Scope Z_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition l_cutF (X:Z) (e:le) (u mu:Z) : bool := (4<=?u) &&& l_highLE e u (u/2) X &&& l_highLE e u (u/2-2) X &&& l_zeroLE e mu X.
Definition l_cutF1 (X:Z) (e:le) (u mu:Z) : bool := (4<=?u) &&& l_highLE e u (u/2) X &&& (if l_highLE e u (u/2-1) X then true else l_highLE e u (u/2-2) X) &&& l_zeroLE e mu X.
Lemma m_cutF X o e u mu : rel o e -> l_cutF X o u mu=true -> lin3ya0_z_ex6u_fast.cutF X e u mu=true. Proof. intro R. unfold l_cutF,lin3ya0_z_ex6u_fast.cutF. mono fail. Qed.
Lemma m_cutF1 X o e u mu : rel o e -> l_cutF1 X o u mu=true -> lin3ya0_z_xe5_num.cutF1 X e u mu=true. Proof. intro R. unfold l_cutF1,lin3ya0_z_xe5_num.cutF1. mono fail. Qed.
(* row two's special tests on entry 0 of the table *)
Lemma highL_t k j U I X : l_highLE (dirL k X j) U I X=true -> lin3ya0_z_w48_c_y01g_fast.highLZ k j U I X=true. Proof. intro H. exact (eq_trans (eq_sym (lin3ya0_z_ex6u_fast.high_l _ _ _ _ _)) (m_highLE _ _ _ _ _ (rel_dir k X j) H)). Qed.
Lemma zeroL_t k j U X : l_zeroLE (dirL k X j) U X=true -> lin3ya0_z_w48_c_y01g_fast.zeroLZ k j U X=true. Proof. intro H. exact (eq_trans (eq_sym (lin3ya0_z_ex6u_fast.zero_l _ _ _ _)) (m_zeroLE _ _ _ _ (rel_dir k X j) H)). Qed.
Lemma leZ_same f g : leZ f g=lin3ya0_z_w48_c_y01g_fast.leZ f g. Proof. exact (eq_trans (leZ_eq f g) (eq_sym (lin3ya0_z_w48_c_y01g_fast.leZ_eq f g))). Qed.
Local Ltac entryZ := unfold gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];unfold topD,topU,gU,gD;destruct (0<=?_);[exact (leZ_same _ _)|reflexivity].
Lemma capG_t c k j U I X : capGW c (direct k X j) U I X=lin3ya0_z_xb7_cap.capGZ c k j U I X. Proof. unfold capGW,lin3ya0_z_xb7_cap.capGZ. entryZ. Qed.
Lemma underG_t k j U I X : underGW (direct k X j) U I X=lin3ya0_z_xf4_cap.underGZ k j U I X. Proof. unfold underGW,lin3ya0_z_xf4_cap.underGZ. entryZ. Qed.
Lemma bandO_t k j U I X : bandOW (direct k X j) U I X=if 0<=?X then lin3ya0_z_w48_c_y01g_fast.leZ (mulU ((8*2^20+4)*16336,0) (topU j X)) (mulD (1,20) (mulD (gD j U I) (kL k j))) else false. Proof. unfold bandOW. entryZ. Qed.
Lemma bandU_t k j U I X : bandUW (direct k X j) U I X=if 0<=?X then lin3ya0_z_w48_c_y01g_fast.leZ (mulU (1,0) (mulU (gU j U I) (kU k j))) (mulD (9*16336,0) (topD j X)) else false. Proof. unfold bandUW. entryZ. Qed.
Lemma band_if (a b c:bool) : (if a then b else false)=true -> (if a then c else false)=true -> (if a then if b then c else false else false)=true. Proof. destruct a,b,c;auto. Qed.
Lemma band_t k j U I X : bandOW (direct k X j) U I X=true -> bandUW (direct k X j) U I X=true -> lin3ya0_z_xk6_cap.bandZ k j U I X=true.
Proof. intros A B. exact (band_if _ _ _ (eq_trans (eq_sym (bandO_t k j U I X)) A) (eq_trans (eq_sym (bandU_t k j U I X)) B)). Qed.
Definition l_crossT (ka:nat) (X u mu:Z) : bool := let e:=dirL ka X 0 in
 l_highLE e (u+1) ((u+1)/2) X &&& l_highLE e (u+1) ((u+1)/2-2) X &&& l_capG3 e u (u/2) X &&& l_zeroLE e mu X &&& l_highLE e (mu+1) 0 X &&& l_capG6 e (mu+1) 0 X.
Definition l_spentT (ka:nat) (X u q mu:Z) : bool := let e:=dirL ka X 0 in l_cutF1 X e (u+1) mu &&& l_underG e u (u/2) X &&& (0<=?u)%Z &&& (q=?1)%Z &&& (u+1<?mu)%Z.
Definition l_leanT2 (ka:nat) (X u q mu:Z) : bool := let e:=dirL ka X 0 in (l_bandO e u (u/2) X &&& l_bandU e u (u/2) X) &&& l_zeroLE e mu X &&& (0<=?u)%Z &&& (q=?0)%Z &&& (u+1<?mu)%Z.
Ltac ands := lazymatch goal with |- (if _ then _ else false)=true -> (if _ then _ else false)=true => apply and_m;ands | |- _ => idtac end.
Lemma m_crossT ka X u mu : l_crossT ka X u mu=true -> lin3ya0_z_xf3_level.crossT ka X u mu=true.
Proof.
 unfold l_crossT,lin3ya0_z_xf3_level.crossT. cbv zeta. ands;first [apply highL_t|apply zeroL_t|intro H;refine (eq_trans (eq_sym (capG_t _ _ _ _ _ _)) _);revert H;first [apply m_capG3|apply m_capG6];apply rel_dir].
Qed.
Lemma m_spentT ka X u q mu : l_spentT ka X u q mu=true -> lin3ya0_z_xf4_num.spentT ka X u q mu=true.
Proof. unfold l_spentT,lin3ya0_z_xf4_num.spentT. cbv zeta. ands;first [exact (same_m _)|intro H;exact (eq_trans (eq_sym (lin3ya0_z_xe5_num.cut_l1 _ _ _ _ _)) (m_cutF1 _ _ _ _ _ (rel_dir _ _ _) H))|intro H;exact (eq_trans (eq_sym (underG_t _ _ _ _ _)) (m_underG _ _ _ _ _ (rel_dir _ _ _) H))]. Qed.
Lemma m_leanT2 ka X u q mu : l_leanT2 ka X u q mu=true -> lin3ya0_z_xk6_num.leanT2 ka X u q mu=true.
Proof.
 unfold l_leanT2,lin3ya0_z_xk6_num.leanT2. cbv zeta. do 4 (apply and_m;[|first [exact (same_m _)|apply zeroL_t]]). intro H. destruct (l_bandO _ _ _ _) eqn:A;[|discriminate H]. rename H into B.
 exact (band_t _ _ _ _ _ (m_bandO _ _ _ _ _ (rel_dir _ _ _) A) (m_bandU _ _ _ _ _ (rel_dir _ _ _) B)).
Qed.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Local Notation allZ := lin3y01g_cap.allZ.
Local Notation corns g := (allZ (fun j=>l_cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M)).
Local Notation top0 g := (l_tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X).
Local Notation top1 g := (l_tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X).
Local Notation tabX := (tabV ka X (S M)).
Definition l_numsF : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& top1 g &&& corns g &&& l_cutF X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>l_cutF X (g (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Definition l_numsXF : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& top1 g &&& corns g &&& l_crossT ka X (9+4*hx+qx) m &&& allZ (fun j=>l_cutF X (g (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)).
Definition l_numsFU : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& top1 g &&& corns g &&& l_spentT ka X (9+4*hx+qx) qx m &&& allZ (fun j=>l_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Definition l_numsFN : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& top1 g &&& corns g &&& l_leanT2 ka X (9+4*hx+qx) qx m &&& allZ (fun j=>l_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Definition l_numsDF : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& top1 g &&& corns g &&& l_cutF1 X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>if lin3ya0_z_xf2_num.kindZ hx D j then l_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Definition l_topF3 (e:le) : bool := let u:=(8+4*hzOf D 0+qzOf D 0)%Z in if l_tightE e u (5+2*hzOf D 0) X then true else l_tightE e u (u/2) X.
Definition l_numsF3 : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& l_topF3 (g 1%nat) &&& corns g &&& l_cutF1 X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>l_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z) (List.seq 0 (S c)).
Definition l_numsKF : bool := let tb:=tabX in let g:=getL ka X tb in
 top0 g &&& allZ (fun j=>l_tightE (g (S j)) (8+4*hzOf D j+qzOf D j) (5+2*hzOf D j) X) (List.seq 0 (S M)) &&&
 l_cutF1 X (g 0%nat) (9+4*hx+qx) m &&& allZ (fun j=>if lin3ya0_z_xf2_num.kindZ hx D j then l_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)%Z else true) (List.seq 0 (S c)).
Local Ltac cuts := first [apply m_cutF;rels|apply m_cutF1;rels|apply m_crossT|apply m_spentT|apply m_leanT2].
Lemma m_numsF : l_numsF=true -> lin3ya0_z_ex6u_fast.numsF ka M c X m hx qx D=true. Proof. unfold l_numsF,lin3ya0_z_ex6u_fast.numsF. cbv zeta. mono cuts. Qed.
Lemma m_numsXF : l_numsXF=true -> lin3ya0_z_xf3_level.numsXF ka M c X m hx qx D=true. Proof. unfold l_numsXF,lin3ya0_z_xf3_level.numsXF. cbv zeta. mono cuts. Qed.
Lemma m_numsFU : l_numsFU=true -> lin3ya0_z_xf4_num.numsFU ka M c X m hx qx D=true. Proof. unfold l_numsFU,lin3ya0_z_xf4_num.numsFU. cbv zeta. mono cuts. Qed.
Lemma m_numsFN : l_numsFN=true -> lin3ya0_z_xk6_num.numsFN ka M c X m hx qx D=true. Proof. unfold l_numsFN,lin3ya0_z_xk6_num.numsFN. cbv zeta. mono cuts. Qed.
Lemma m_numsDF : l_numsDF=true -> lin3ya0_z_xg2_dates.numsDF ka M c X m hx qx D=true. Proof. unfold l_numsDF,lin3ya0_z_xg2_dates.numsDF. cbv zeta. mono cuts. Qed.
Lemma m_numsF3 : l_numsF3=true -> lin3ya0_z_xg3_num.numsF3 ka M c X m hx qx D=true. Proof. unfold l_numsF3,lin3ya0_z_xg3_num.numsF3,l_topF3,lin3ya0_z_xg3_num.topF3. cbv zeta. mono cuts. Qed.
Lemma m_numsKF : l_numsKF=true -> lin3ya0_z_xk4_wide.numsKF ka M c X m hx qx D=true. Proof. unfold l_numsKF,lin3ya0_z_xk4_wide.numsKF. cbv zeta. mono cuts. Qed.
Definition v_ex6u_fast_numsF : bool := if l_numsF then true else lin3ya0_z_xg8_line.q_ex6u_fast_numsF ka M c X m hx qx D.
Lemma v_ex6u_fast_numsF_ok : v_ex6u_fast_numsF=lin3ya0_z_ex6u_fast.numsF ka M c X m hx qx D. Proof. unfold v_ex6u_fast_numsF. rewrite lin3ya0_z_xg8_line.q_ex6u_fast_numsF_ok. apply keep,m_numsF. Qed.
Definition v_xg2_dates_numsDF : bool := if l_numsDF then true else lin3ya0_z_xg8_line.q_xg2_dates_numsDF ka M c X m hx qx D.
Lemma v_xg2_dates_numsDF_ok : v_xg2_dates_numsDF=lin3ya0_z_xg2_dates.numsDF ka M c X m hx qx D. Proof. unfold v_xg2_dates_numsDF. rewrite lin3ya0_z_xg8_line.q_xg2_dates_numsDF_ok. apply keep,m_numsDF. Qed.
Definition v_xf3_level_numsXF : bool := if l_numsXF then true else lin3ya0_z_xh0_fastgen.q_xf3_level_numsXF ka M c X m hx qx D.
Lemma v_xf3_level_numsXF_ok : v_xf3_level_numsXF=lin3ya0_z_xf3_level.numsXF ka M c X m hx qx D. Proof. unfold v_xf3_level_numsXF. rewrite lin3ya0_z_xh0_fastgen.q_xf3_level_numsXF_ok. apply keep,m_numsXF. Qed.
Definition v_xg3_num_numsF3 : bool := if l_numsF3 then true else lin3ya0_z_xg8_more.q_xg3_num_numsF3 ka M c X m hx qx D.
Lemma v_xg3_num_numsF3_ok : v_xg3_num_numsF3=lin3ya0_z_xg3_num.numsF3 ka M c X m hx qx D. Proof. unfold v_xg3_num_numsF3. rewrite lin3ya0_z_xg8_more.q_xg3_num_numsF3_ok. apply keep,m_numsF3. Qed.
Definition v_xf4_num_numsFU : bool := if l_numsFU then true else lin3ya0_z_xg8_more.q_xf4_num_numsFU ka M c X m hx qx D.
Lemma v_xf4_num_numsFU_ok : v_xf4_num_numsFU=lin3ya0_z_xf4_num.numsFU ka M c X m hx qx D. Proof. unfold v_xf4_num_numsFU. rewrite lin3ya0_z_xg8_more.q_xf4_num_numsFU_ok. apply keep,m_numsFU. Qed.
Definition v_xk4_wide_numsKF : bool := if l_numsKF then true else lin3ya0_z_xk4_fast.numsKQ ka M c X m hx qx D.
Lemma v_xk4_wide_numsKF_ok : v_xk4_wide_numsKF=lin3ya0_z_xk4_wide.numsKF ka M c X m hx qx D. Proof. unfold v_xk4_wide_numsKF. rewrite lin3ya0_z_xk4_fast.numsKQ_ok. apply keep,m_numsKF. Qed.
Definition v_xk6_num_numsFN : bool := if l_numsFN then true else lin3ya0_z_xk6_fast.numsRQ ka M c X m hx qx D.
Lemma v_xk6_num_numsFN_ok : v_xk6_num_numsFN=lin3ya0_z_xk6_num.numsFN ka M c X m hx qx D. Proof. unfold v_xk6_num_numsFN. rewrite lin3ya0_z_xk6_fast.numsRQ_ok. apply keep,m_numsFN. Qed.
End Tests.
End WidthS.

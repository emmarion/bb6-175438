
From L3 Require lin3xu0_fast lin3xu8_arr lin3xu8_reg lin3xu0_arr lin3xs4_fast lin3xg8_reg lin3xh0_fastgen lin3xt5_tab lin3xt5_base.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3e221_loop lin3w48_pow lin3w48_fast lin3xg8_pow lin3y03_num.
From L3 Require Import lin3xe2_num lin3xs4_reg lin3xu0_state lin3xu0_kind lin3xu0_reg lin3xu0_fast lin3xu8_reg.
Local Open Scope Z_scope.
Local Notation tabQ := lin3xg8_reg.q_w48_fast_table.
Local Notation getQ := lin3xg8_reg.q_w48_fast_getE.
Local Notation ltabN := (lin3xt5_tab.ltab lin3xt5_base.pp lin3xt5_base.a1v lin3xt5_base.m1v lin3xt5_base.b1v lin3xt5_base.n1v lin3xt5_base.m2v lin3xt5_base.n2v).
From L3 Require lin3xv4_num lin3xv4_state lin3xv4_reg lin3ya0_width lin3ya0_z_w48_fast lin3ya0_z_w48_pow lin3ya0_z_xg8_pow lin3ya0_z_xg8_reg.
Local Notation gDQ := lin3xg8_reg.q_w48_fast_gDe.
Local Notation gUQ := lin3xg8_reg.q_w48_fast_gUe.
Local Notation rootQ := lin3xg8_reg.q_y03_num_rootT.
(* lin3xv4_fast (stage lin3xv4): a fast copy of lin3xv4_reg.leanLevelT, EQUAL to it for all arguments (leanQ_ok): rows from three up by the logarithmic tests of lin3xu0_fast, then the wide paid test (class width), then the 1024-bit tests; row two at the class width with the products of lin3ya0_z_xg8_pow.  No law. *)
Local Notation safeQ := lin3xg8_reg.q_w48_fast_safeE.
Local Notation zeroQ := lin3xg8_reg.q_w48_fast_zeroE.
Local Notation over3Q := lin3xg8_reg.q_w48_fast_over3E.
Local Notation tollQ := lin3xg8_reg.q_w48_fast_tollE.
Local Notation cutQ := lin3xg8_reg.q_w48_fast_cutE.
Local Notation highQ := lin3xg8_reg.q_w48_fast_highE.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation mU := lin3ya0_z_xg8_pow.mulUq.
Local Notation mD := lin3ya0_z_xg8_pow.mulDq.
Local Notation gUW := lin3ya0_z_xg8_reg.q_w48_fast_gUe.
Local Notation gDW := lin3ya0_z_xg8_reg.q_w48_fast_gDe.
Local Notation cutW := lin3ya0_z_xg8_reg.q_w48_fast_cutE.
Local Notation leW := lin3ya0_z_w48_fast.leZ.
Local Notation tabQW := lin3ya0_z_xg8_reg.q_w48_fast_table.
Local Notation getQW := lin3ya0_z_xg8_reg.q_w48_fast_getE.
Definition geQ (e:ent) (U I X a b:Z) : bool := (0<=?X) &&& leW (mU (2^20*a+b,0) (eTU e)) (mD (2^20*b,0) (mD (gDW e U I) (eKL e))).
Definition leQ (e:ent) (U I X a b:Z) : bool := (0<=?X) &&& leW (mU (b,0) (mU (gUW e U I) (eKU e))) (mD (a,0) (eTD e)).
Lemma geQ_ok e U I X a b : geQ e U I X a b=lin3xv4_num.geE e U I X a b.
Proof. unfold geQ,lin3xv4_num.geE. rewrite lin3ya0_z_xg8_reg.q_w48_fast_gDe_ok,lin3ya0_z_xg8_pow.mulUq_ok,!lin3ya0_z_xg8_pow.mulDq_ok. reflexivity. Qed.
Lemma leQ_ok e U I X a b : leQ e U I X a b=lin3xv4_num.leE e U I X a b.
Proof. unfold leQ,lin3xv4_num.leE. rewrite lin3ya0_z_xg8_reg.q_w48_fast_gUe_ok,!lin3ya0_z_xg8_pow.mulUq_ok,lin3ya0_z_xg8_pow.mulDq_ok. reflexivity. Qed.
Definition leanTQ k (e:ent) (U M X:Z) : bool := lin3w48_c_w12_level.bigT k U &&& (U+2<=?M)%Z &&& lin3ya0_z_xg8_reg.q_w48_fast_safeE e (U-1) X &&& geQ e U (U/2) X 8 1 &&& leQ e U (U/2) X 1066 100 &&&
 (if Z.even U then geQ e U (U/2) X 867 100 else true) &&& lin3ya0_z_xg8_reg.q_w48_fast_zeroE e (M-1) X.
Lemma leanTQ_ok k e U M X : leanTQ k e U M X=lin3xv4_state.leanT k e U M X.
Proof. unfold leanTQ,lin3xv4_state.leanT. rewrite !geQ_ok,leQ_ok,lin3ya0_z_xg8_reg.q_w48_fast_safeE_ok,lin3ya0_z_xg8_reg.q_w48_fast_zeroE_ok. reflexivity. Qed.
Definition paidQ k (e:ent) (U M X:Z) (st:rstate) : bool := match st with Paid => lin3w48_c_w12_level.bigT k U &&& cutW e U M X | _ => false end.
Lemma paidQ_ok k e U M X st : paidQ k e U M X st=lin3xv4_state.paidW k e U M X st.
Proof. destruct st;try reflexivity. cbn [paidQ lin3xv4_state.paidW]. rewrite lin3ya0_z_xg8_reg.q_w48_fast_cutE_ok. reflexivity. Qed.
Fixpoint rowsKWQ k (X:Z) (ok:bool) (lt:list lin3xt5_row.lent) (tb tw:list ent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => (if ok &&& logT k lt j b U M kd then true else if paidQ k (getQW k X tw j) U M X (kind0 U M kd) then true else rowKQ k (getQ k X tb j) X b U M kd)
   &&& rowsKWQ k X ok lt tb tw (S j) (isCarry (kind0 U M kd)) ((U-9)/4) us' end.
Lemma rowsKWQ_ok k X n tb tw tb' tw' (H:forall j,getQ k X tb j=direct k X j) (H':forall j,tb' j=direct k X j) (G:forall j,getQW k X tw j=tw' j) us : forall j b M,
 rowsKWQ k X (lin3xt5_tab.okL k X) (ltabN k X n) tb tw j b M us=lin3xv4_state.rowsKW k X tb' tw' j b M us.
Proof.
 induction us as [|[U kd] us IH];intros j b M;[reflexivity|]. cbn [rowsKWQ lin3xv4_state.rowsKW]. unfold lin3xv4_state.rowKW. rewrite IH,rowKQ_ok,paidQ_ok,H,H',G. match goal with |- (if ?a then _ else false)=(if ?c then _ else false) => assert (Q:a=c);[|rewrite Q;reflexivity] end.
 destruct (lin3xt5_tab.okL k X &&& logT k (ltabN k X n) j b U M kd) eqn:E;[|reflexivity].
 apply both in E. destruct E as (O & L). rewrite (logT_ok _ _ _ _ _ _ _ _ O L). symmetry. match goal with |- (if ?c then _ else _)=_ => case c end;reflexivity.
Qed.
Definition leanRowsQ (k z:nat) (X F:Z) (rows:list (Z*rkind)) : bool :=
 let us:=lin3xe2_reg.fill (3+z) (F+1)%Z rows in let tb:=tabQ k X 3 in let tw:=tabQW k X (3+z) in match us with
 | nil => false
 | (U2,_)::us3 => let vs:=statesK ((U2-9)/4)%Z us3 in leanTQ k (getQW k X tw 0) U2 (F+1)%Z X &&& rowsKWQ k X (lin3xt5_tab.okL k X) (ltabN k X (3+z)) tb tw 1 false ((U2-9)/4)%Z us3 &&&
    lin3xu8_arr.newT ((U2,Paid)::vs) &&& lin3w48_c_w12_level.isF1 (List.last (rowsFr (lin3xv4_state.leanNext U2) vs) (lin3xv4_state.leanNext U2)) end.
Lemma leanRowsQ_ok k z X F rows : leanRowsQ k z X F rows=lin3xv4_reg.leanRows k z X F rows.
Proof.
 unfold leanRowsQ,lin3xv4_reg.leanRows. cbv zeta. rewrite !lin3xg8_reg.q_w48_fast_table_ok,!lin3ya0_z_xg8_reg.q_w48_fast_table_ok.
 assert (G:forall j,getQ k X (table k X 3) j=direct k X j) by (intro j;rewrite lin3xg8_reg.q_w48_fast_getE_ok;apply get_eq).
 assert (G2:forall j,getQW k X (lin3ya0_z_w48_fast.table k X (3+z)) j=lin3ya0_z_w48_fast.getE k X (lin3ya0_z_w48_fast.table k X (3+z)) j) by (intro j;apply lin3ya0_z_xg8_reg.q_w48_fast_getE_ok).
 destruct (lin3xe2_reg.fill (3+z) (F+1)%Z rows) as [|[U2 kd] us3];[reflexivity|].
 rewrite (rowsKWQ_ok k X (3+z) _ _ (getE k X (table k X (3+z))) _ G (get_eq k X (3+z)) G2),G2,leanTQ_ok. reflexivity.
Qed.
Definition leanQ (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let C:=pC t in numG k z t &&&
 (if lin3xs4_fast.q_xs4_reg_oneStop n0 (pS t) (pQ t) then true else lin3xs4_fast.q_xs4_reg_twoStop n0 (pS t) (pQ t)) &&& lin3xs4_reg.plainR (pR t) &&& rootQ k (pR t) C &&& leanRowsQ k z X ((C-12)/4)%Z (rowsAll t).
Theorem leanQ_ok n0 z t : leanQ n0 z t=lin3xv4_reg.leanLevelT n0 z t.
Proof. unfold leanQ,lin3xv4_reg.leanLevelT. cbv zeta. rewrite lin3xs4_fast.q_xs4_reg_oneStop_ok,lin3xs4_fast.q_xs4_reg_twoStop_ok,lin3xg8_reg.q_y03_num_rootT_ok,leanRowsQ_ok. reflexivity. Qed.
End WidthS.

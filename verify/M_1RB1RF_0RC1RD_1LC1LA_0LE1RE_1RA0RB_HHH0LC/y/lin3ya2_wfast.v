(* lin3ya2_wfast, by hand (stage lin3ya2, B2): THE ONE FAST ROW TEST UNDER EVERY CHECKER OF THE BASE, EQUAL TO THE PLAIN TESTS FOR ALL ARGUMENTS AND ALL WIDTHS.
   rowK_fast: the test of ONE row of the walk of lin3ya2_wstate (Paid, Tall, Tie, Odd, Spent, Carry, and the row after a Carry), in logarithms, by products when they do not show it; rowsK_fast_eq, rowsK_by: any list of rows.
   freeRv, freeLv, prodTv, lineTv = freeR, freeL (lin3ya0_free), prodT (lin3ya3_prod), lineT (lin3ya3_line).
   HOW TO USE:  Lemma ok : @freeR (W b) n0 z t=true. Proof. apply freeR_fast. vm_cast_no_check (eq_refl true). Qed.   (prodT_fast, freeL_fast, lineT_fast, rowsK_by alike) *)
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require lin3xt5_row lin3w48_c_w12_level lin3ya0_z_xg8_reg lin3ya0_z_xg8_high lin3ya0_z_xg8_pow lin3ya0_z_w48_pow lin3ya0_z_w54_wfast lin3ya3_z_xe2_test lin3ya0_z_xe6_ap lin3ya2_wrow lin3ya8_z_xu0_state lin3ya0_z_xe2_test lin3ya3_z_xt3_floorodd lin3ya3_fast lin3ya3_line lin3ya3_prod lin3xh0_reg lin3xh0_line lin3ya2_wall.
From L3 Require Import lin3w48_fast lin3xe2_num lin3xu0_state lin3xu0_kind lin3ya0_z_w48_fast lin3ya2_wbase lin3ya2_wtest lin3ya2_wrows lin3ya2_wstate lin3ya0_free.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition l_oddW k (e:le) (U M X:Z) : bool := (U mod 2=?1)%Z &&& (U+2<=?M)%Z &&& bigT k U &&& l_safeE e (U-1) X &&& (if l_over3E e U (U/2) X then true else l_over20E e U (U/2) X) &&& (if l_underAE e U (U/2) X then true else l_underE e U (U/2) X)
 &&& l_highE e (U+1) ((U+1)/2) X &&& l_highE e (U+1) ((U+1)/2-2) X &&& l_zeroE e (M-1) X.
Definition l_testS k (e:le) (U M X:Z) (st:rstate) : bool := match st with
 | Paid => bigT k U &&& l_cutE e U M X
 | Tall => bigT k U &&& (l_safeE e (U-1) X &&& l_tollE e U (U/2) X &&& l_zeroE e (M-1) X &&& (9<=?U)%Z &&& (U<?M)%Z)
 | Tie => (9<=?U)%Z &&& (U=?M)%Z &&& l_safeE e (U-1) X
 | Odd => if l_oddRowS3 k e U M X then true else l_oddW k e U M X
 | Spent => l_evenRowE k e U M X
 | Carry => l_safeE e (U-1) X &&& l_over3E e U (U/2) X &&& l_cap5W e U (U/2) X &&& l_zeroE e (M-1) X &&& (U mod 4=?0)%Z &&& (U+2<=?M)%Z &&& bigT k U end.
Definition l_raiseT (b:bool) (e:le) (M X:Z) (st:rstate) : bool := if b then match st with Paid => true | Tie => false | _ => l_zeroE e M X end else true.
Definition l_rowK k (e:le) (X:Z) (b:bool) (U M:Z) (kd:rkind) : bool := match kd with
 | Norm => if U<?M then if bigT k U &&& l_cutE e U M X then true else (9<=?U) &&& bigT k U &&& l_safeE e (U-1) X &&& l_zeroE e (M-1) X &&& (if l_highE e U (U/2) X &&& l_highE e U (U/2-2) X then true else l_tollE e U (U/2) X &&& (if b then l_zeroE e M X else true))
           else l_raiseT b e M X Tie &&& l_testS k e U M X Tie
 | _ => l_raiseT b e M X (kind0 U M kd) &&& l_testS k e U M X (kind0 U M kd) end.
Lemma m_testS k o e U M X st : rel o e -> l_testS k o U M X st=true -> testS k e U M X st=true.
Proof. intro R. unfold l_testS,testS,tallT,tallE,carryT,oddW,l_oddW. change (@lin3ya8_z_xu0_state.cap5E wdt) with (@lin3ya2_wrow.cap5W wdt). destruct st;mono ltac:(first [apply m_oddRowS3;rels|apply m_evenRowE;rels]). Qed.
Lemma m_raiseT b o e M X st : rel o e -> l_raiseT b o M X st=true -> raiseT b e M X st=true.
Proof. intro R. unfold l_raiseT,raiseT. destruct b;[|auto]. destruct st;mono fail. Qed.
Lemma m_rowK k o e X b U M kd : rel o e -> l_rowK k o X b U M kd=true -> rowK k e X b U M kd=true.
Proof.
 intro R. unfold l_rowK,rowK,rowS. destruct kd;[destruct (U<?M) eqn:J;[destruct (bigT k U &&& l_cutE o U M X) eqn:Q;[intros _|]|]| |].
 { apply lin3xe2_num.both in Q. destruct Q as (B & C). apply (m_cutE _ _ _ _ _ R) in C. unfold cutE in C. do 5 (apply lin3xe2_num.both in C;let A:=fresh "A" in destruct C as (C & A)). rewrite C,B,A2,A,A1,A0. reflexivity. }
 all: mono ltac:(first [apply m_testS;rels|apply m_raiseT;rels]). Qed.
(* the same row by products *)
Definition q_rowK := ltac:(let b:=eval cbv beta delta [rowK rowS testS raiseT tallT tallE carryT oddW lin3ya3_z_xe2_test.oddRowS lin3ya0_z_xe2_test.over4E lin3ya3_z_xt3_floorodd.over20E lin3ya8_z_xu0_state.cap5E] in rowK in
 let b:=eval pattern lin3ya0_z_w48_fast.safeE,lin3ya0_z_w48_fast.zeroE,lin3ya0_z_w48_fast.highE,lin3ya0_z_w48_fast.tollE,lin3ya0_z_w48_fast.cutE,lin3ya0_z_w48_fast.over3E,lin3ya0_z_w48_fast.underE,lin3ya0_z_xe6_ap.underAE,lin3ya0_z_w54_wfast.evenRowE,lin3ya0_z_w48_pow.mulU,lin3ya0_z_w48_pow.mulD,lin3ya0_z_w48_fast.gUe,lin3ya0_z_w48_fast.gDe in b in
 match b with ?G _ _ _ _ _ _ _ _ _ _ _ _ _ => let r:=eval cbv beta in (G lin3ya0_z_xg8_reg.q_w48_fast_safeE lin3ya0_z_xg8_reg.q_w48_fast_zeroE lin3ya0_z_xg8_reg.q_w48_fast_highE lin3ya0_z_xg8_reg.q_w48_fast_tollE lin3ya0_z_xg8_reg.q_w48_fast_cutE lin3ya0_z_xg8_reg.q_w48_fast_over3E lin3ya0_z_xg8_reg.q_w48_fast_underE lin3ya0_z_xg8_high.q_xe6_ap_underAE lin3ya0_z_xg8_reg.q_w54_wfast_evenRowE lin3ya0_z_xg8_pow.mulUq lin3ya0_z_xg8_pow.mulDq lin3ya0_z_xg8_reg.q_w48_fast_gUe lin3ya0_z_xg8_reg.q_w48_fast_gDe) in exact r end).
Lemma q_rowK_ok k e X b U M kd : q_rowK k e X b U M kd=rowK k e X b U M kd.
Proof.
 unfold q_rowK,rowK,rowS,testS,raiseT,tallT,tallE,carryT,oddW,lin3ya3_z_xe2_test.oddRowS,lin3ya0_z_xe2_test.over4E,lin3ya3_z_xt3_floorodd.over20E,lin3ya8_z_xu0_state.cap5E. destruct kd,b;cbv beta iota;try (destruct (kind0 _ _ _);cbv beta iota);
 rewrite ?lin3ya0_z_xg8_reg.q_w48_fast_safeE_ok,?lin3ya0_z_xg8_reg.q_w48_fast_zeroE_ok,?lin3ya0_z_xg8_reg.q_w48_fast_highE_ok,?lin3ya0_z_xg8_reg.q_w48_fast_tollE_ok,?lin3ya0_z_xg8_reg.q_w48_fast_cutE_ok,?lin3ya0_z_xg8_reg.q_w48_fast_over3E_ok,?lin3ya0_z_xg8_reg.q_w48_fast_underE_ok,?lin3ya0_z_xg8_high.q_xe6_ap_underAE_ok,?lin3ya0_z_xg8_reg.q_w54_wfast_evenRowE_ok,?lin3ya0_z_xg8_pow.mulUq_ok,?lin3ya0_z_xg8_pow.mulDq_ok,?lin3ya0_z_xg8_reg.q_w48_fast_gUe_ok,?lin3ya0_z_xg8_reg.q_w48_fast_gDe_ok;reflexivity.
Qed.
(* one row: logarithms, else products on its own entry *)
Definition rowK_fast k X tb (j:nat) (b:bool) (U M:Z) (kd:rkind) : bool := if l_rowK k (getL k X tb j) X b U M kd then true else q_rowK k (lin3ya0_z_xg8_reg.q_w48_fast_direct k X j) X b U M kd.
Theorem rowK_fast_eq k X n j b U M kd : rowK_fast k X (tabV k X n) j b U M kd=rowK k (direct k X j) X b U M kd.
Proof. unfold rowK_fast. rewrite q_rowK_ok,lin3ya0_z_xg8_reg.q_w48_fast_direct_ok. apply keep. rewrite <-(get_eq k X n j). apply m_rowK,rel_get. Qed.
Fixpoint rowsL k (X:Z) (lt:list lin3xt5_row.lent) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := match us with
 | nil => true | (U,kd)::us' => rowK_fast k X lt j b U M kd &&& rowsL k X lt (S j) (isCarry (kind0 U M kd)) ((U-9)/4) us' end.
Lemma rowsL_eq k X n tb us : (forall j,tb j=direct k X j) -> forall j b M,rowsL k X (tabV k X n) j b M us=rowsK k X tb j b M us.
Proof. intro H. induction us as [|[U kd] us IH];intros j b M;[reflexivity|]. cbn [rowsL rowsK]. rewrite IH,rowK_fast_eq,H. reflexivity. Qed.
Definition rowsK_fast k (X:Z) (j:nat) (b:bool) (M:Z) (us:list (Z*rkind)) : bool := rowsL k X (tabV k X (j+length us-1)) j b M us.
Theorem rowsK_fast_eq k X n j b M us : rowsK_fast k X j b M us=rowsK k X (getE k X (table k X n)) j b M us.
Proof. apply rowsL_eq. intro. apply get_eq. Qed.
Theorem rowsK_by k X tb j b M us : (forall j,tb j=direct k X j) -> rowsK_fast k X j b M us=true -> rowsK k X tb j b M us=true.
Proof. intros H T. unfold rowsK_fast in T. rewrite (rowsL_eq k X _ tb us H) in T. exact T. Qed.
(* THE FOUR CHECKERS *)
Definition freeRv : nat->nat->lin3xh0_reg.anyLevel->bool := lin3ya2_wall.v_xs3_fast_allR9q.
Definition freeLv : nat->lin3xh0_line.anyLine->bool := lin3ya2_wall.v_xm9_fast_allL4q.
Definition prodTv : nat->nat->lin3xh0_reg.anyLevel->bool := lin3ya2_wall.v_fast_prodTq.
Definition lineTv : nat->lin3xh0_line.anyLine->bool := lin3ya2_wall.v_line_lineTq.
Theorem freeRv_eq n0 z t : freeRv n0 z t=freeR n0 z t. Proof. exact (eq_trans (lin3ya2_wall.v_xs3_fast_allR9q_ok n0 z t) (freeR_eq n0 z t)). Qed.
Theorem freeLv_eq N t : freeLv N t=freeL N t. Proof. exact (eq_trans (lin3ya2_wall.v_xm9_fast_allL4q_ok N t) (freeL_eq N t)). Qed.
Theorem prodTv_eq n0 z t : prodTv n0 z t=lin3ya3_prod.prodT n0 z t. Proof. exact (eq_trans (lin3ya2_wall.v_fast_prodTq_ok n0 z t) (lin3ya3_fast.prodT_eq n0 z t)). Qed.
Theorem lineTv_eq N t : lineTv N t=lin3ya3_line.lineT N t. Proof. exact (eq_trans (lin3ya2_wall.v_line_lineTq_ok N t) (lin3ya3_line.lineT_eq N t)). Qed.
Theorem freeR_fast n0 z t : freeRv n0 z t=true -> freeR n0 z t=true. Proof. rewrite freeRv_eq. exact (fun H=>H). Qed.
Theorem freeL_fast N t : freeLv N t=true -> freeL N t=true. Proof. rewrite freeLv_eq. exact (fun H=>H). Qed.
Theorem prodT_fast n0 z t : prodTv n0 z t=true -> lin3ya3_prod.prodT n0 z t=true. Proof. rewrite prodTv_eq. exact (fun H=>H). Qed.
Theorem lineT_fast N t : lineTv N t=true -> lin3ya3_line.lineT N t=true. Proof. rewrite lineTv_eq. exact (fun H=>H). Qed.
End WidthS.

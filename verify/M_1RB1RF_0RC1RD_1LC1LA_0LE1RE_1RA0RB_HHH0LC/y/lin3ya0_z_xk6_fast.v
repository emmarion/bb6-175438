(* lin3ya0_z_xk6_fast: lin3xk6_fast, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3e221_loop lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3w48_fast lin3ya0_z_w48_fast lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3y01h_cap lin3ex6u_fast lin3ya0_z_ex6u_fast lin3xe5_num lin3ya0_z_xe5_num lin3xe5_level lin3ya0_z_xe5_level lin3xg2_dates lin3ya0_z_xg2_dates lin3xg2_level lin3ya0_z_xg2_level lin3xk6_cap lin3ya0_z_xk6_cap lin3xk6_num lin3ya0_z_xk6_num lin3xk6_level lin3ya0_z_xk6_level.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3w48_fast lin3ya0_z_w48_fast lin3xg8_reg lin3ya0_z_xg8_reg lin3xg8_line lin3ya0_z_xg8_line lin3xg8_pow lin3ya0_z_xg8_pow lin3xg8_tac.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xk6_fast.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Local Notation leZ := lin3ya0_z_w48_c_y01g_fast.leZ.
Definition bandE (e:ent) (U I X:Z) : bool :=
 if 0<=?X then if leZ (mulUq ((8*2^20+4)*16336,0) (eTU e)) (mulDq (1,20) (mulDq (q_w48_fast_gDe e U I) (eKL e)))
  then leZ (mulUq (1,0) (mulUq (q_w48_fast_gUe e U I) (eKU e))) (mulDq (9*16336,0) (eTD e)) else false else false.
Lemma band_l k X j U I : bandE (direct k X j) U I X=lin3ya0_z_xk6_cap.bandZ k j U I X.
Proof.
 unfold bandE. rewrite !mulUq_ok,!mulDq_ok,q_w48_fast_gDe_ok,q_w48_fast_gUe_ok.
 unfold gUe,gDe,direct,entOf. cbn [eMU eLU eMD eLD eKU eKL eTD eTU]. unfold lin3ya0_z_xk6_cap.bandZ,lin3ya0_z_w48_c_w11_tests.topD,lin3ya0_z_w48_c_w11_tests.topU,lin3ya0_z_w48_c_w11_tests.gU,lin3ya0_z_w48_c_w11_tests.gD. reflexivity.
Qed.
Definition leanE (e:ent) (X u q mu:Z) : bool :=
 if (if (if (if bandE e u (u/2) X then q_ex6u_fast_zeroLE e mu X else false) then 0<=?u else false) then q=?0 else false) then u+1<?mu else false.
Lemma lean_l k X u q mu : leanE (direct k X 0) X u q mu=lin3ya0_z_xk6_num.leanT2 k X u q mu.
Proof. unfold leanE,lin3ya0_z_xk6_num.leanT2. rewrite band_l,q_ex6u_fast_zeroLE_ok,lin3ya0_z_ex6u_fast.zero_l. reflexivity. Qed.
Section Tests.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition numsRQ : bool :=
 let tb:=q_w48_fast_table ka X (S (S M)) in let g:=q_w48_fast_getE ka X tb in
 if (if (if (if q_ex6u_fast_tightE (g 0%nat) (8+4*hx+qx) (5+2*hx) X then q_ex6u_fast_tightE (g 1%nat) (8+4*hzOf D 0+qzOf D 0) (5+2*hzOf D 0) X else false)
  then lin3y01h_cap.allZ (fun j=>q_ex6u_fast_cornE (S j) (g (S j)) (g (S (S j))) (8+4*hzOf D (S j)+qzOf D (S j)) (5+2*hzOf D (S j)) X) (List.seq 0 M) else false)
  then leanE (g 0%nat) X (9+4*hx+qx) qx m else false) then lin3y01h_cap.allZ (fun j=>q_xe5_num_cutF1 X (g (S j)) (tz D j) (mz hx D j-1)) (List.seq 0 (S c)) else false.
Lemma numsRQ_ok : numsRQ=lin3ya0_z_xk6_num.numsFN ka M c X m hx qx D.
Proof.
 unfold numsRQ,lin3ya0_z_xk6_num.numsFN. cbv zeta. rewrite !q_w48_fast_table_ok.
 assert (EL:leanE (q_w48_fast_getE ka X (table ka X (S (S M))) 0) X (9+4*hx+qx) qx m=lin3ya0_z_xk6_num.leanT2 ka X (9+4*hx+qx) qx m) by (rewrite q_w48_fast_getE_ok,get_eq;apply lean_l).
 rewrite EL. eqs ltac:(lin3ya0_width.swap @q_w48_fast_getE @q_w48_fast_getE_ok;lin3ya0_width.swap @q_ex6u_fast_tightE @q_ex6u_fast_tightE_ok;lin3ya0_width.swap @q_ex6u_fast_cornE @q_ex6u_fast_cornE_ok;lin3ya0_width.swap @q_xe5_num_cutF1 @q_xe5_num_cutF1_ok).
Qed.
End Tests.
Definition rowsRQ := ltac:(let b:=eval cbv beta delta [lin3ya0_z_xk6_num.rowsFN] in lin3ya0_z_xk6_num.rowsFN in let b:=eval pattern lin3ya0_z_xk6_num.numsFN in b in match b with ?G _ => let r:=eval cbv beta in (G numsRQ) in exact r end).
Lemma rowsRQ_ok ka M c X m hx qx D C Q : rowsRQ ka M c X m hx qx D C Q=lin3ya0_z_xk6_num.rowsFN ka M c X m hx qx D C Q.
Proof. unfold rowsRQ,lin3ya0_z_xk6_num.rowsFN. cbv zeta. eqs ltac:(lin3ya0_width.swap @numsRQ @numsRQ_ok). Qed.
Definition passStopQ (N:nat) (r:LineLevel) : bool := match lS r with CrossFour | MergeLift => false | _ => q_ex6u_base_stopT N r end.
Definition lineRowLQ (N:nat) (r:LineLevel) : bool := match lR r with
 | Ordinary => if passStopQ N r then q_xg2_level_baseG (lin3xg2_dates.onRow rowsRQ) q_xe5_level_rootT32 N r else false | _ => false end.
Theorem lineRowLQ_eq N r : lineRowLQ N r=lin3ya0_z_xk6_level.lineRowL N r.
Proof.
 rewrite <-lin3ya0_z_xk6_level.lineRowL_eq. unfold lineRowLQ,lin3ya0_z_xk6_level.lineRowLF. destruct (lR r);try reflexivity.
 rewrite (q_xg2_level_baseG_ok (lin3xg2_dates.onRow rowsRQ) (lin3xg2_dates.onRow lin3ya0_z_xk6_num.rowsFN) _ lin3ya0_z_xe5_level.rootT32 (onRow_ext _ _ rowsRQ_ok) q_xe5_level_rootT32_ok).
 unfold passStopQ,lin3ya0_z_xk6_level.passStop. rewrite q_ex6u_base_stopT_ok. reflexivity.
Qed.
End WidthS.

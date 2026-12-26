From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3y01h_cap lin3xk4_wide lin3xk4_fast lin3xe5_num lin3xg2_dates lin3y01g_cap.
From L3 Require Import lin3ex6u_base lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3xt5_tab lin3xt5_base lin3xt5_line.
Import ListNotations.
Local Open Scope Z_scope.
(* lin3ya2_numsk: moved here from lin3xt5_line, statements unchanged: the row function lin3xk4_wide.numsKF in logarithms.  It alone needs lin3xk4_wide, whose imports reach level files. *)
Section Lines.
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Hypothesis p_high : p<=1022.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Variable T0 : list lent.
Hypothesis LT : forall j l,0<=X -> pos (kU ka 0) -> pos (kL ka 0) -> nth_error T0 j=Some l -> good p (direct ka X j) l.
Local Notation tights := (lin3xt5_line.tights p M D T0).
Local Notation cutsD := (lin3xt5_line.cutsD p c hx D T0).
Definition numsKL : bool := okL ka X &&&
 (at_ T0 0 (fun l=>tightL p l (8+4*hx+qx) (5+2*hx)) &&& tights &&&
  at_ T0 0 (fun l=>cutLL p l (9+4*hx+qx) m) &&& cutsD).
Lemma numsK_l : numsKL=true -> lin3xk4_wide.numsKF ka M c X m hx qx D=true.
Proof.
 unfold numsKL,lin3xk4_wide.numsKF. change @lin3y01h_cap.allZ with @lin3y01g_cap.allZ. intro H. apply both in H. destruct H as (O & H). cbv zeta. parts.
 repeat match goal with E:at_ _ _ (fun l=>tightL _ l _ _)=true |- _ => apply (tight_g p p_low0 p_high ka M X T0 LT O) in E | E:at_ _ _ (fun l=>cutLL _ l _ _)=true |- _ => apply (cut1_g p p_low0 p_high ka M X T0 LT O) in E
  | E:cutsD=true |- _ => apply (cuts_g p p_low0 p_high ka M c X hx D T0 LT O) in E | E:tights=true |- _ => apply (tights_g p p_low0 p_high ka M X D T0 LT O) in E end.
 put. reflexivity.
Qed.
End Lines.
Section Eq.
Variables (ka M c:nat) (X m hx qx:Z) (D:list Z).
Definition numsKN : bool := let T:=ltv ka X M in if numsKL pp ka M c X m hx qx D T then true else lin3xk4_fast.numsKQ ka M c X m hx qx D.
Theorem numsKN_ok : numsKN=lin3xk4_wide.numsKF ka M c X m hx qx D.
Proof. unfold numsKN. cbv zeta. rewrite lin3xk4_fast.numsKQ_ok. apply keep. exact (numsK_l pp pp_low pp_high ka M c X m hx qx D (ltv ka X M) (fun j l=>ltv_good ka X M j l)). Qed.
End Eq.
(* the same loop against the plain form *)
Theorem numsKN_s ka M c X m hx qx D : numsKN ka M c X m hx qx D=lin3xk4_wide.numsK ka M c X m hx qx D. Proof. rewrite numsKN_ok. apply lin3xk4_wide.nums_eqK. Qed.

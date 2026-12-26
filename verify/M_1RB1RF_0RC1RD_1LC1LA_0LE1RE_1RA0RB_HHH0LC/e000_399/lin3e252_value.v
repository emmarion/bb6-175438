From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e16_turn lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e237_value lin3e245_cross lin3e245_fire lin3e238_cross lin3e236_deposit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma measured_data4 ka x g rho m s inc :
 let P:=front3 ka in
 measured4 ka x g rho m s inc ->
 15*(Z.of_N (deposit s m inc)-6)=yield3 P x g /\
 15*Z.of_N (bOf (fourthSize ka) s)=price3 P x g-15*phi3 P 0+15*final3 P.
Proof.
 intros P ((S0a & O & J & T) & E).
 assert (H:even4 ka=S (pc3 P)) by (unfold even4,pc3,P;lia).
 assert (Q:odd3 P=fourthSize ka) by (unfold odd3,pc3,fourthSize,Pnx,P;lia).
 rewrite H,psiE_cells in E.
 fold P in O,J,T. fold (pc3 P) in J,T. change (15*psi (FO (fourthSize ka) tE) s=price3 P x g) in J.
 split.
 - rewrite psiO_cells in J. unfold yield3,deposit,bigToken.
   unfold height3 in E. fold P in E. lia.
 - unfold phi3,final3. rewrite Q,(bOf_psi _ _ S0a). lia.
Qed.

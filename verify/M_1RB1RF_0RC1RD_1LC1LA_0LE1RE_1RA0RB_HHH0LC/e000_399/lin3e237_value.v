From L3 Require lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e16_child lin3e16_turn lin3e20_zone lin3e27_merge lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e224_cross lin3e230_cross lin3e230_fire lin3e236_measure lin3e236_deposit.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pc3 (P:nat):=(2*P+3)%nat.
Definition odd3 P := (2*pc3 P+3)%nat.
Definition phi3 P s := psi (FO (odd3 P) tE) s.
Definition final3 P := Z.of_nat (lin3s3_fdesc.usedEndF (odd3 P) t1)+Z.of_nat (cQ (odd3 P)).
Definition price3 P x g :=
 CD P-30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)).
Definition yield3 P x g :=
 price3 P x g+
 15*((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4))+
 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55).
Lemma measured_data ka x g rho m s inc :
 let P:=upperP ka in
 measured ka x g rho m s inc ->
 15*(Z.of_N (deposit s m inc)-6)=yield3 P x g /\
 15*Z.of_N (bOf (third ka) s)=price3 P x g-15*phi3 P 0+15*final3 P.
Proof.
 intros P ((S0a & O & J & T) & E).
 assert (H:qHigh ka=S (pc3 P)) by (unfold qHigh,pc3,P;lia).
 assert (Q:odd3 P=third ka) by (unfold odd3,pc3,third,Pnx,P;lia).
 rewrite H,psiE_cells in E.
 fold P in O,J,T. fold (pc3 P) in J,T. change (15*psi (FO (third ka) tE) s=price3 P x g) in J.
 split.
 - rewrite psiO_cells in J. unfold yield3,deposit,bigToken.
   unfold heightU in E. fold P in E. lia.
 - unfold phi3,final3. rewrite Q,(bOf_psi _ _ S0a). lia.
Qed.

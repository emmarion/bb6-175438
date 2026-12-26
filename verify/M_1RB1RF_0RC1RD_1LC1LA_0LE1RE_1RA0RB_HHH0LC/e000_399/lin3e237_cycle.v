From L3 Require lin3b1_jump lin3e16_child lin3e19_cert lin3e223_place lin3e227_relay lin3e227_upper lin3e228_two lin3e229_facts lin3e230_cost lin3e236_push lin3e236_turns lin3e237_value lin3e27_geo lin3e27_law lin3e27_merge lin3e34_tr lin3e38_fin lin3e38_k2 lin3e38_up lin3e39_cyc lin3e39_link lin3e9_unit lin3m2_ahalf lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_geo lin3e27_merge lin3e27_law lin3e34_tr lin3e38_k2 lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_cyc lin3e38_up lin3e223_place lin3e227_upper lin3e227_relay lin3e228_two lin3e229_facts lin3e236_turns lin3e236_push lin3e237_value lin3e38_fin lin3e230_cost.
Import ListNotations.
Local Open Scope Z_scope.
Definition trainGap (st:lst) := match st with (_,_,Some g,_)=>g | _=>0%N end.
Definition backGap (st:lst) := match st with (_,_,_,Some g)=>g | _=>0%N end.
Definition give3 ka :=
 let P:=upperP ka in
 EXG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition cost3 ka :=
 let P:=upperP ka in
 phiG lam2 (kap2K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P).
Local Opaque lin3e35_kap.PK balanceAt KR lin3e8_arith.gOut lin3e8_arith.trR psi OGc PEc cOv FF CD.
Theorem cycle_values ka i t rs y :
 let st:=triple ka i t rs y in let P:=upperP ka in
 let x:=highLast ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st in
 let g:=trainGap st in let gf:=backGap st in let u:=last rs 0 in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 last (after3 ka i t rs y) 0=T4G lam2 (kap2K ka) u /\
 forall X b,
 15*(X-6)=yield3 P x g ->
 15*b=price3 P x g-15*phi3 P 0+15*final3 P ->
 15*(X-6)=give3 ka u /\
 15*(thirdGap P gf-b)=15*Z.of_nat (y-2)+cost3 ka u.
Proof.
 intros st P x g gf u K R (((Inv & A) & A0) & (( _ & B) & B0) & ((_ & C) & C0) & ((_ & D) & D0)).
 pose proof (lvk2_K _ K) as L. fold (upperP ka) in L. fold P in L.
 set (a:=balanceAt ka i t).
 set (b:=balanceAt ka (nextEight i) (twoExtra t)).
 set (c:=balanceAt ka (twice nextEight i) (twice twoExtra t)).
 set (d:=balanceAt ka (thrice nextEight i) (thrice twoExtra t)).
 pose proof (cycL_vals _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d Inv R
   A (capSb_ok _ _ _ _ _ A0) B (capSb_ok _ _ _ _ _ B0)
   C (capSb_ok _ _ _ _ _ C0) D (capSb_ok _ _ _ _ _ D0)) as V.
 destruct V as (_ & _ & _ & _ & _ & J & _).
 split;[exact J|]. intros X Z0 E F.
 pose proof (cycL_newborn _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d Inv R
   A (capSb_ok _ _ _ _ _ A0) B (capSb_ok _ _ _ _ _ B0)
   C (capSb_ok _ _ _ _ _ C0) D (capSb_ok _ _ _ _ _ D0) X Z0 E F) as W.
 rewrite nat_N_Z in W. exact W.
Qed.

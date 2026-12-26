From L3 Require lin3b1_jump lin3e16_child lin3e19_cert lin3e227_upper lin3e230_cost lin3e236_deposit lin3e236_fresh lin3e237_cycle lin3e237_value lin3e243_affine lin3e243_range lin3e244_cap lin3e244_loop lin3e244_move lin3e245_last lin3e251_loaded lin3e251_loop lin3e27_law lin3e27_merge lin3e38_lvl lin3e38_up lin3e39_inst lin3e39_link lin3e40_l3 lin3e41_cyc lin3e9_unit lin3m2_ahalf lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e16_child lin3e19_cert lin3e27_merge lin3e27_law lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e236_fresh lin3e237_value lin3e237_cycle lin3e245_last lin3e236_deposit lin3e40_l3 lin3e38_up lin3e41_cyc lin3e230_cost.
Import ListNotations.
From L3 Require Import lin3e243_range lin3e243_affine lin3e244_cap lin3e244_move lin3e244_loop lin3e251_loaded lin3e251_loop lin3e38_lvl lin3e39_inst.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition give4 ka :=
 let P:=front3 ka in
 EXG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true) (CD P) (FF (pc3 P)) (Z.of_nat (pc3 P)).
Definition cost4 ka :=
 let P:=front3 ka in
 phiG lam3 (kap3K ka) (KR P) (tollL P) (128*4^Z.of_nat P)
  (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
  (psi (FE (2*S P+2) tE) 0) (Z.of_nat (cOv (2*S P+2))) (CD P) (FF (pc3 P))
  (phi3 P 0) (final3 P) (Z.of_nat (debc (pc3 P))+U16' P).
Local Opaque lin3e35_kap.PK KR lin3e8_arith.gOut lin3e8_arith.trR psi OGc PEc cOv FF CD.
Theorem cycle4_values ka r h u rs y :
 let st:=fill3 ka r u rs y in let P:=front3 ka in
 let d:=shift3 ka (3+u) r in let x:=frontLast ka d st in
 let g:=trainGap st in let gf:=backGap st in let t:=last rs 0 in
 (3<=ka)%nat -> rs<>[] -> series3 ka r h -> (5+length rs+u<=h)%nat ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 last (rebuilt3 ka d st) 0=T4G lam3 (kap3K ka) t /\
 forall X b,
 15*(X-6)=yield3 P x g ->
 15*b=price3 P x g-15*phi3 P 0+15*final3 P ->
 15*(X-6)=give4 ka t /\
 15*(thirdGap P gf-b)=15*Z.of_nat (y-2)+cost4 ka t.
Proof.
 intros st P d x g gf t K R F Len U.
 set (a:=shift3 ka u r) in *.
 set (b:=shift3 ka (S u) r). set (c:=shift3 ka (S (S u)) r).
 set (s1:=start3 ka r u rs y).
 set (s2:=advance3 ka b s1).
 pose proof (start3_length ka r u rs y) as L1. fold s1 in L1.
 destruct (two_shapes ka r (S u) s1 I) as (J & J' & L2 & _ & L3).
 fold b c s2 st in L2,L3,J'.
 change (length (rsOf st)=S (length (rsOf s1))) in L3.
 destruct (next_zone ka r h u (freshL rs y) K F ltac:(lia) ltac:(change (length rs+u<=h)%nat;lia) U I) as (V & _).
 change (aligned3 ka b s1) in V.
 destruct (next_zone ka r h (S u) s1 K F ltac:(lia) ltac:(lia) V J) as (W & _).
 change (aligned3 ka c s2) in W.
 destruct (next_zone ka r h (S (S u)) s2 K F ltac:(lia) ltac:(lia) W J') as (T & _).
 change (aligned3 ka d st) in T.
 pose proof (series_cap ka r h u rs F ltac:(lia)) as A.
 pose proof (series_cap ka r h (S u) (rsOf s1) F ltac:(lia)) as B.
 pose proof (series_cap ka r h (S (S u)) (rsOf s2) F ltac:(lia)) as C.
 pose proof (series_cap ka r h (3+u) (rsOf st) F ltac:(lia)) as D.
 pose proof (lvg3_K ka K) as L. change (PL ka 2) with P in L.
 pose proof (cycG_vals _ _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d
    (proj1 U) R (proj2 U) A (proj2 V) B (proj2 W) C (proj2 T) D) as Z0.
 destruct Z0 as (_ & _ & _ & _ & _ & Z1 & _).
 split;[exact Z1|]. intros X m E Y.
 pose proof (cycG_newborn _ _ _ _ _ _ _ _ _ _ _ L rs (N.of_nat (y-2)) a b c d
    (proj1 U) R (proj2 U) A (proj2 V) B (proj2 W) C (proj2 T) D X m E Y) as Z2.
 rewrite nat_N_Z in Z2. exact Z2.
Qed.

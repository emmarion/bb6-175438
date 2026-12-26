From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e237_cycle lin3e243_affine lin3e243_range lin3e244_cap lin3e245_last lin3e245_fire lin3e38_up lin3e251_loaded lin3e236_deposit lin3e223_place lin3e230_cost lin3e251_loop lin3e252_cycle lin3e252_link lin3e252_amount lin3e39_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition syncedAt ka rs y v :=
 synced4 ka (last rs 0%Z) (Z.of_nat (y-2)) /\
 balance4 ka (last rs 0%Z) (Z.of_nat (y-2))=v.
Definition update4 ka v := (lamT 2*v+kapT ka 2)%Z.
Lemma transfer4 ka r h u rs y g gf rho m s inc :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in let a:=deposit s m inc in
 let v:=balance4 ka (last rs 0%Z) (Z.of_nat (y-2)) in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 z=(rsOf z,topSix ka,Some g,Some gf) ->
 measured4 ka (frontLast ka d z) g rho m s inc ->
 (Z.of_nat y<=2*thirdGap (front3 ka) gf)%Z ->
 (Z.of_N (Z.to_N (thirdGap (front3 ka) gf))-Z.of_N (bOf (fourthSize ka) s)=v)%Z /\
 syncedAt ka xs (N.to_nat a) (budget4 ka (last rs 0%Z)) /\
 (synced4 ka (last rs 0%Z) (Z.of_nat (y-2)) ->
  syncedAt ka xs (N.to_nat a) (update4 ka v)).
Proof.
 intros z d xs a v K R F Len Al St M Y.
 assert (G:trainGap z=g) by (rewrite St;reflexivity).
 assert (B:backGap z=gf) by (rewrite St;reflexivity).
 destruct (measure_cycle4 ka r h u rs y g gf rho m s inc K R F Len Al G B Y M)
   as (_ & E & U & H & T).
 fold a in U,H,T. fold v in E.
 assert (L:(2<=a)%N) by (unfold a,deposit,bigToken;lia).
 assert (P:Z.of_nat (N.to_nat a-2)=(Z.of_N a-2)%Z) by lia.
 assert (Q:last xs 0%Z=next4 ka (last rs 0%Z))
    by exact (proj1 (cycle4_values ka r h u rs y K R F Len Al)).
 split;[exact E|]. unfold syncedAt. rewrite Q.
 rewrite E in T. split.
 - split;[rewrite P;exact H|exact (previous4 _ _ _ L U)].
 - intro I. rewrite P. exact (conj H (T I)).
Qed.

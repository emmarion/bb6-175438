From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3r20_round lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3r20_jumpc lin3e196_short lin3e190_merge lin3e204_marker lin3e204_room lin3e38_lvk lin3e205_arrival lin3e205_pair lin3e208_value lin3e208_gaps lin3e209_drop lin3e197_turn lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e204_end lin3e209_supply lin3e216_room lin3e213_train lin3e213_contact lin3e213_pair lin3e20_zone lin3e214_end lin3e215_cut lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma gap_ceiling ka i x y u c :
 3<=ka -> S (S (S i))<=i0K ka -> c<=4 ->
 (0<=backI (PbK ka) (atV ka i) x)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 afterV ka i x y u c<=y.
Proof.
 intros K J C H U.
 pose proof (before_train ka _ u c K J C U) as T.
 pose proof (high_value ka _ K J) as F.
 pose proof (PZ ka K). pose proof (lZ ka K).
 unfold afterV. cbv zeta.
 pose proof (grown (P0K ka) (arriveV ka (S (S i))-Z.of_nat (gap4 ka (S (S i)) u c))%Z ltac:(lia) ltac:(lia)) as L.
 pose proof (four_pos (S (tsize (P0K ka)))).
 pose proof (four_pos (S (S (PbK ka)))).
 unfold remains,beyondDb,gdead,endI,postI. lia.
Qed.
Lemma scale_room n :
 let ka:=S (S n)+2 in let p:=sizeV (t0 n) in let z:=countT ka+sizeM ka in
 10<=p /\ p+4<=z /\ (3*p4 (S p)<=p4 z)%Z.
Proof.
 intros ka p z. destruct (sizes n) as (H & M & _).
 assert (10<=p /\ p+4<=z).
 { unfold p,z,ka,sizeV,countT,tsize,sizeM,PEof,PK. unfold wide in M. lia. }
 split;[lia|]. split;[lia|].
 pose proof (compare_p4 (S (S p)) z ltac:(lia)) as Q.
 rewrite base_scale in Q. pose proof (four_pos (S p)). lia.
Qed.
Lemma next_reserve q p d y t :
 10<=p /\ p<=q<=2*p -> (2*value q d<3*p4 q)%Z ->
 t+4<=p+q -> (Z.of_nat y<=p4 (p+q))%Z ->
 let z:=p+q in
 (p4 t+16*Z.of_nat (S z)+24 <=nextV z (trainOut q p d) y)%Z.
Proof.
 intros A H L Y z. pose proof (lin3e214_end.upper _ _ _ A H) as T.
 pose proof (compare_p4 t z ltac:(unfold z;lia)).
 pose proof (lin3e38_lvk.p4_lin z ltac:(unfold z;lia)) as M.
 rewrite <-p4_eq in M. unfold nextV,dvValue. fold z in T,Y. lia.
Qed.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep lin3r20_round lin3r20_jumpc lin3e190_merge lin3e194_cut.
Local Open Scope nat_scope.
Lemma high_index z V y B :
 Result (familyO z) (lin3e215_cut.posO z V y) B ->
 (16*Z.of_nat (S z)+24<=nextV z V y)%Z ->
 (LpN (S z)+1 < stopAt (familyO z) (lin3e215_cut.posO z V y))%N.
Proof.
 intros ((J & E & _) & _) T.
 set (j:=stopAt (familyO z) (lin3e215_cut.posO z V y)) in *.
 unfold offset,psi,lin3e215_cut.posO,familyO in E.
 change (bias [0] (S z) tE) with (Kc (FO (S z) tE) 0) in E.
 unfold Kc in E.
 change (offR (FO (S z) tE) 0) with (LpN (S z)+1)%N in E.
 cbn [levF baseF tlen tc length] in E. lia.
Qed.

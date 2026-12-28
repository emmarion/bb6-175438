(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require Helper TM.
From L3 Require Import b2_to_s3_walk e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl e197_to_e356_size
 e201_to_e203_parent e206_to_e618_low e209_to_zq_tail e210_to_e690_price e21_to_e196_balance e361_to_h04_return e363_to_e489_up e37_to_e127_toti
 e50_to_e87_run e93_to_e191_boundary e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e214_rear.
Import lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap lin3e205_four lin3e208_marker lin3e116_abs lin3e203_ret lin3e209_supply lin3e209_drop
 lin3e212_bill lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Lemma mark_bound p I :
 (I<=p4 (S (2*p+3)))%Z ->
 (markV p I <= 8*p4 (tsize p))%Z.
Proof.
 intro H.
 assert (E: (p4 (tsize p)=64*p4 (S p)*p4 (S (2*p+3)))%Z).
 { unfold tsize. rewrite p4plus,p4plus. change (p4 3) with 64%Z. ring. }
 pose proof (four_pos (S p)) as A.
 pose proof (four_pos (S (S p))) as C.
 pose proof (trv_formula (S p) (I1of (shift0 I) p)) as T.
 assert (L:(I1of (shift0 I) p+2<=8*p4 (S (2*p+3)))%Z).
 { unfold I1of,shift0. rewrite <-p4_eq.
   assert (K:(16<=p4 (S (2*p+3)))%Z).
   { change 16%Z with (p4 2). rewrite !p4_eq. apply Z.pow_le_mono_r;lia. }
   destruct (Nat.even (bres I));lia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 (S p)) ltac:(lia) L).
 unfold markV. rewrite E. rewrite fourS in A. pose proof (four_pos p).
 revert T H0. generalize (trv (S p) (I1of (shift0 I) p)) (I1of (shift0 I) p) (p4 (S (2*p+3))).
 assert (J:(4<=p4 (S p))%Z) by (rewrite fourS;lia).
 revert J. generalize (p4 (S p)). clear. intros. nia.
Qed.
Lemma leftover q I g : 1<=q -> (I<=8*p4 q)%Z ->
 (power q<=Z.of_nat g)%Z -> (p4 q<=Z.of_nat (remains q I g))%Z.
Proof.
 intros Q U H. pose proof (p4_Lp (q-1)) as T.
 replace (S (q-1)) with q in T by lia.
 unfold power in H. rewrite <-p4_eq in H.
 replace (q+3) with (S (S (S q))) in H by lia. rewrite !fourS in H.
 unfold remains,gdead. rewrite fourS. lia.
Qed.
Lemma rear_bound ka i x y u c :
 3<=ka -> S (S (S i))<=i0K ka ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (p4 (tsize (P0K ka)) <= Z.of_nat (afterV ka i x y u c))%Z.
Proof.
 intros K J Y U. destruct (start4 ka i K ltac:(lia)) as (_ & _ & (A & _) & _).
 pose proof (supply ka i x y K A Y) as S1.
 destruct (metered ka (S (S i)) u K ltac:(lia) U) as (e & X & n & _ & _ & L & E & _).
 pose proof (Ew_ub X) as T. rewrite L,E,<-p4_eq in T.
 unfold afterV. cbv zeta. apply leftover; [unfold tsize;lia|apply mark_bound;lia|lia].
Qed.
End lin3e214_rear.

Module lin3h03_near.
Import lin3r_round lin3w_wipe lin3e137_cnt lin3e205_turn lin3e360_open.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma seven_pair m Fb s r : lin3w_wipe.CHr (from_index m Fb 7) [2;s] [Tp] r =
 input (S m+2) 7 s (from_index m Fb 9) r.
Proof.
 rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
 reflexivity.
Qed.
End lin3h03_near.

Module lin3h21_exact.
Import lin3r_rules lin3t_round lin3b1_jump lin3r20_round lin3e196_short lin3e190_merge lin3c3_marker lin3e204_room lin3e216_room lin3e361_end lin3e136_gap
 lin3e213_contact lin3e38_lvk lin3e213_train lin3e35_kap lin3e36_res lin3e209_supply lin3e209_drop lin3e203_ret lin3e213_pair lin3e214_rear lin3e216_gap
 lin3e203_parent lin3e201_apply lin3e201_law lin3e216_five lin3e218_space lin3e218_limit lin3e218_zero lin3e9_inv lin3e218_return lin3e361_merge
 lin3e361_train lin3h03_start lin3e360_gap lin3e219_value lin3e221_loop lin3h04_contact lin3e93_sweep lin3h04_return lin3e225_return lin3e225_start
 lin3e363_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma irr_rear3 n g x y V u c r :
 let ka:=S (S n)+2 in let p:=P0K ka in
 4<=i0K ka ->
 (4*power (tsize p)<=Z.of_nat y<=3*p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (0<=backI (PbK ka) (atV ka 1) x)%Z ->
 (0<=V<=p4 (S (lin3e203_parent.sizeV (t0 n))))%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S p))%Z -> c<=4 ->
 lin3e218_space.ample (lin3e218_return.depth n) g ->
 exists Y H,
 (p4 (countT ka)<=Z.of_nat Y<=p4 (lin3e216_five.height ka))%Z /\
 lin3e218_space.slack (lin3e218_return.depth n) H /\
 (forall z2, lin3e203_parent.sizeV (t0 n)<=z2 -> lin3e218_space.ample z2 g ->
   lin3e218_space.slack z2 H) /\
 mk6 *> irrBack n g x y V u c r = rearPair n Y H r /\ H<=g.
Proof.
 intros ka p I (Y & Y1) X WV U C Room.
 assert (K:3<=ka) by (unfold ka;lia).
 pose proof (rear_bound ka 1 x y u c K I Y U) as Z.
 pose proof (lin3e216_gap.gap_ceiling ka 1 x y u c K I C X U) as Y2.
 pose proof (proj2 (proj2 (scale_room n))) as D2.
 change (3*p4 (S (lin3e203_parent.sizeV (t0 n)))<=p4 (lin3e216_five.height ka))%Z in D2.
 exists (lin3e209_drop.afterV ka 1 x y u c).
 exists (remains (lin3e203_parent.sizeV (t0 n)) V (g-lin3e201_law.needed (t0 n))).
 split;[split;[exact Z|lia]|]. split.
 - exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) (Nat.le_add_r _ _) Room (proj2 WV)).
 - split;[|split;[reflexivity|]].
   + intros z2 S2 A2.
     exact (slack_bound (t0 n) _ _ _ (proj1 (sizes n)) S2 A2 (proj2 WV)).
   + pose proof (four_pos (S (lin3e203_parent.sizeV (t0 n)))) as P4. destruct WV as [V0 _].
     unfold lin3e203_ret.remains,lin3e136_gap.gdead. clear - P4 V0. lia.
Qed.
Lemma contact_count n g b y :
 let ka:=S (S n)+2 in let q:=PK ka in
 short_space q g ->
 (Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (Z.of_nat y<=p4 (height ka))%Z -> (0<=contactV n g b y)%Z ->
 (Z.of_nat (count0 (depth n) (contactV n g b y) (contactB n g b y))<=110*p4 (depth n))%Z.
Proof.
 intros ka q F B Y V.
 destruct (upper_scales n) as (D & T & L & W). cbv zeta in D,T,L,W. change (lin3e221_loop.level n) with ka in D,T,L.
 assert (Z0:5<=depth n) by (unfold depth,sizeV;lia).
 pose proof (return_cost q g F) as C. cbv zeta in C.
 pose proof (compare_p4 q (depth n) ltac:(unfold q;lia)) as C1.
 pose proof (compare_p4 _ _ T) as C2. pose proof (compare_p4 _ _ L) as C3.
 unfold contactB. fold ka q.
 apply (return_limit (depth n) (trainBill q g+b) (countT ka) (sizeV (t0 n)) y
   (contactV n g b y) Z0 (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) T) W);[lia|lia|exact V].
Qed.
(* The contact over the root's rear: its counter, its rest and its run *)
Lemma contact_out n e b Y Hh g l X0 r :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in let V:=contactV n e b Y in let m:=count0 z V (contactB n e b Y) in
 short_space (PK ka) e -> (16*p4 (baseE ka)<=Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat Y<=p4 (lin3e216_five.height ka))%Z -> lin3e218_space.slack z Hh -> Hh<=g ->
 ((0<=V)%Z /\ (Z.of_nat m<=110*p4 z)%Z /\ (196*p4 z<=Z.of_nat (residue0 z V Hh))%Z /\ (Z.of_nat (residue0 z V Hh)<=Z.of_nat g)%Z) /\
 (3*p4 z<=Z.of_nat m)%Z /\ near (PK ka) e (lin3r_round.ls l (btoks [X0])) b (rearPair n Y Hh r) -[tm]->+ contactOut n e b Y l X0 Hh r.
Proof.
 intros ka z V m Se (Lb & Bb) Yr Sl Hg. assert (H:3<=ka) by (unfold ka;lia). pose proof (PZ ka H) as Pg.
 assert (Bs:(p4 (S (PK ka))+12*Z.of_nat (sizeE (PK ka))<=Z.of_nat b)%Z).
 { replace (baseE ka) with (S (PK ka)) in Lb by (unfold baseE,PK;lia).
   pose proof (lin3e38_lvk.p4_lin (S (PK ka)) ltac:(unfold PK;lia)) as Lin.
   rewrite <-p4_eq in Lin. unfold sizeE,tailSize. lia. }
 destruct (short_contact n e b Y Hh l X0 r Se (conj Bs Bb) Yr Sl) as ((Res & _) & Vp & Cont).
 destruct (contact_floor ka e b H Se ltac:(clear - Bb;lia)) as (_ & Fl).
 pose proof (gain (lin3e203_parent.sizeV (t0 n)) (lin3e216_five.height ka) _ Y Fl) as Gn.
 unfold lin3e216_five.height in Gn. rewrite <-reset_value in Gn. change (4*p4 z<=credit z V)%Z in Gn.
 assert (K5:5<=z) by (unfold z,lin3e218_return.depth,lin3e203_parent.sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ K5) as Up. rewrite <-p4_eq in Up.
 split;[split;[exact Vp|]|split;[|exact Cont]].
 - split;[exact (contact_count n e b Y Se Bb (proj2 Yr) Vp)|]. split;[exact Res|].
   pose proof (lin3e213_contact.base_range (width0 z)) as Br. pose proof (four_pos z) as P4.
   unfold residue0,free0. clear - Gn Br P4 Hg. lia.
 - unfold m,count0,bias,normal,width0. cbn [baseF tlen tc length]. clear - Gn K5 Up;lia.
Qed.
End lin3h21_exact.

(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d25_to_s5_absorb e206_to_e482_bill e210_to_e690_price e221_to_e308_gate e225_to_e226_exit
 e237_to_xx0_contact e27_to_e38_up e39_to_w48_pow e93_to_e191_boundary e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e280_gap.
Import lin3e276_enter lin3b2_rle lin3e11_inv lin3e276_trail lin3e9_inv lin3e20_zone lin3e30_lv2 lin3e34_tr lin3e9_ret lin3e223_place.
Local Open Scope nat_scope.
Definition restored P r rs a Rt :=
 let ys:=removelast (newL P r rs) in
 runsZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt.
Lemma restore_row P d rs u x Bs a Rt :
 left_labels P rs d u x Bs ->
 gapsR Bs ([S0]^^(N.to_nat (a-2)) *> den Rt 0inf)=
 [S0]^^(N.to_nat (bigToken u x-2)) *>
 den (restored P d rs a Rt) 0inf.
Proof.
 intros E. unfold left_labels in E.
 set (ys:=removelast (newL P d rs)) in *.
 destruct (newGs_labels _ _ _ a _ E) as [A B].
 rewrite gapsR_new,A,B,N2Z.id.
 change ([S0]^^(N.to_nat (bigToken u x-2)) *> trailR (gapsOf P ys++[(a-2)%N]) (den Rt 0inf)=
    [S0]^^(N.to_nat (bigToken u x-2)) *> denZ P [(gapsOf P ys++[(a-2)%N],None,None)] Rt).
 rewrite denZ_cons. reflexivity.
Qed.
Lemma returned_token P x g u m e : measured_child P x g u m e -> bigToken u m=Z.to_N (lin3e257_div.token P x g).
Proof. intros (_ & _ & _ & H). change (Z.of_N (bigToken u m)=lin3e257_div.token P x g) in H. rewrite <-H. symmetry. apply N2Z.id. Qed.
End lin3e280_gap.

Module lin3e281_clear.
Import lin3e41_tow lin3e34_tr lin3e38_up.
Local Open Scope nat_scope.
Definition empty_row d r st a : lst :=
 (removelast (newL (dP d) r (rsOf st)),(a-2)%N,None,None).
End lin3e281_clear.

Module lin3e246_phase.
Import lin3e233_middle lin3e213_contact lin3e233_word lin3t_round lin3b1_jump lin3e190_merge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition stoppedOdd q r dst l s m G :=
 lin3e233_middle.middle q (atOdd q s G) /\
 holding (firstOdd q (atOdd q s G)) (mass (FO q t1) s (N.to_nat m) (N.to_nat G)) l r dst.
End lin3e246_phase.

Module lin3e242_limit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition finalSize q p := 2+(p+q).
Local Open Scope Z_scope.
End lin3e242_limit.

Module lin3e292_price.
Import lin3e20_zone lin3e233_middle lin3e213_contact lin3e233_word lin3e246_phase lin3t_round lin3b1_jump lin3r13_psi lin3e190_merge lin3e237_value
 lin3e276_enter lin3e257_div lin3e16_turn lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition reading P x g G :=
 price3 P x g / 15 - G - p4 (S (S (Pnx P))) + 4*Z.of_nat (S (Pnx P))+9.
Definition weight P x g G :=
 Z.to_nat (token P x g-5-price3 P x g/15+G).
Lemma read_child P x g G s m e :
 let q:=S (Pnx P) in let I:=Z.of_N G+Z.of_N e-4 in
 measured_child P x g s m e ->
 reading P x g I=atOdd q s G /\
 weight P x g I=mass (FO q t1) s (N.to_nat m) (N.to_nat G).
Proof.
 intros q I (_ & _ & E & J). fold q in E.
 assert (D:price3 P x g/15=psi (FO q tE) s+Z.of_N e-4) by lia.
 unfold reading,weight,atOdd,I. fold q. rewrite D. split;[ring|].
 pose proof (psi_t1 q s) as T. unfold psi in T. unfold psi,mass. lia.
Qed.
Lemma read_odd P x g G s m e l r c :
 let q:=S (Pnx P) in let H:=Z.of_N G+Z.of_N e-4 in let I:=reading P x g H in
 measured_child P x g s m e -> stoppedOdd q r c l s m G ->
 lin3e233_middle.middle q I /\ holding (firstOdd q I) (weight P x g H) l r c.
Proof.
 intros q H I M R. destruct (read_child P x g G s m e M) as (V & B). fold H in V,B.
 unfold I. rewrite V,B. exact R.
Qed.
End lin3e292_price.

Module lin3e529_amount.
Import lin3e230_cost lin3e292_price.
Local Open Scope nat_scope.
Definition stopValue P x g gf := reading P x g (thirdGap P gf).
Definition stopMass P x g gf := weight P x g (thirdGap P gf).
End lin3e529_amount.

Module lin3e529_install.
Import lin3r_round lin3r_rules lin3b2_rle lin3e9_inv lin3e9_ret lin3e9_unit lin3e20_asc lin3e20_zone lin3e34_tr lin3e41_tow lin3e230_enter
 lin3e233_word lin3e280_gap lin3e213_contact lin3e223_place lin3b1_jump lin3e526_child lin3e525_tick.
Local Open Scope nat_scope.
(* An upward walk from balance r reaches a stop, where Hold is true. Once v
   is paid there, the gaps on the way back make the rows (next v). *)
Definition leads P r z Rt (Hold:side->Q*tape->Prop) (next:nat->list lev) :=
 forall s n Y l, (s<=2*LpN (S P))%N -> (Z.of_N Y-Z.of_N (bOf (S P) s)=r)%Z ->
 exists dst Bs, upAt P l s n Y (denZ P z Rt) -[tm]->* dst /\ ge2 Bs /\ Hold (ls l (btoks Bs)) dst /\
 forall v R, gapsR Bs ([S0]^^v *> den R 0inf)=[S0]^^(N.to_nat (bigToken s n-2)) *> denZ P (next v) R.
(* One more row in front. It is crossed in one step, and its own token does
   not depend on what is paid beyond it. *)
Lemma row_leads d r rs g gf z Rt Hold next :
 let P:=dP d in let x:=lastPaid P r rs in
 readyRow d r rs g gf -> leads (Pnx P) (further P x g gf) z Rt Hold next ->
 leads P r (lvOf P (rs,sixGap P,Some g,Some gf)::z) Rt Hold (fun v=>lvOf P (visitSlot P r rs (sixGap P) (Some g) (Some gf))::next v).
Proof.
 intros P x B Lead s n Y l S0 R.
 destruct (ready_child d r rs g gf s n Y B S0 R) as (Bs & u & m & e & E & T & U & J & Run).
 destruct (Lead u m _ (ls l (btoks Bs)) (proj1 U) J) as (dst & Cs & H & Ge & End & Back).
 exists dst,(Cs++Bs). split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l (runsZ (Pnx P) z Rt))) H)|].
 split;[apply Forall_app;exact (conj Ge T)|]. split;[rewrite btoks_app,lin3w_wipe.ls_append;exact End|].
 intros v R'. rewrite gapsR_app,(Back v R'),(returned_token _ _ _ _ _ _ U).
 exact (restore_row _ _ _ _ _ _ (Z.to_N (lin3e257_div.token P x g)) (runsZ (Pnx P) (next v) R') E).
Qed.
(* A visit beyond the rows is a request. It says how the register stops there, for every word behind the
   rows, and which tape it leaves for every amount v that may come back. *)
Definition exits P r z (Stop:side->side->Q*tape->Prop) next :=
 forall Rt, leads P r z Rt (fun l=>Stop l (den Rt 0inf)) next.
(* The register of the last row stops as an odd register of size q. *)
Definition turnStop q (l r:side) c := exists I B,
 lin3e233_middle.middle q I /\ (Z.of_nat B<=8*lin3e93_sweep.p4 q)%Z /\ holding (firstOdd q I) B l r c.
End lin3e529_install.

Module lin3e526_stop.
Import lin3b2_rle lin3e280_gap lin3e281_clear lin3e230_cost lin3e292_price lin3e529_install lin3e41_tow lin3e20_zone lin3e34_tr lin3e529_amount
 lin3e213_contact lin3e526_child lin3e525_tick lin3e276_stop lin3e233_word lin3e230_enter lin3r_round lin3e9_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap.
(* The row can send its register over its end. *)
Definition shortPath d (row:lst) (r:Z) : Prop :=
 match row with
 | (rs,G,Some g,Some gf) => G=sixGap (dP d) /\ budgeted d r rs /\ readyRow d r rs g gf /\ short_input (dP d) (lastPaid (dP d) r rs) g gf
 | _ => False
 end.
Theorem short_leads d r rs G g gf Rt : let P:=dP d in let q:=S (Pnx P) in let x:=lastPaid P r rs in
 let row:lst:=(rs,G,Some g,Some gf) in
 shortPath d row r -> leads P r [lvOf P row] Rt
  (fun l c=>lin3e233_middle.middle q (stopValue P x g gf) /\ holding (firstOdd q (stopValue P x g gf)) (stopMass P x g gf) l (den Rt 0inf) c)
  (fun v=>[lvOf P (empty_row d r row (N.of_nat (v+2)))]).
Proof.
 intros P q x row (-> & _ & B & A) s n Y l S0 R.
 destruct (ready_child d r rs g gf s n Y B S0 R) as (Bs & u & m & e & E & T & U & _ & Run).
 destruct B as (Scan & _ & _ & (C & _) & V).
 assert (J:5<=P) by (pose proof (proj1 (proj1 Scan));unfold P;lia).
 pose proof (measured_short P _ g gf u m e J A (Z.le_trans 0 3 _ ltac:(lia) C) V U) as M.
 fold P in V. exists (upAt (Pnx P) (ls l (btoks Bs)) u m (childGap P gf e) (den Rt 0inf)),Bs.
 split;[exact (progress_evstep _ _ _ (Run l Rt))|]. split;[exact T|]. split.
 - assert (G0:thirdGap P gf=(Z.of_N (childGap P gf e)+Z.of_N e-4)%Z) by (pose proof (proj1 (proj2 U)) as Fe;fold P in Fe;unfold childRoom in V;unfold childGap;lia).
   unfold stopValue,stopMass. rewrite G0. apply (read_odd P _ g (childGap P gf e) _ _ _ _ _ _ U).
   split;[exact M|]. unfold upAt. rewrite lin3d31_orbit.phiO_N.
   exact (odd_register (S (Pnx P)) u _ _ _ _ ltac:(unfold P,Pnx;lia) (proj1 U) M).
 - intros v R'. replace v with (N.to_nat (N.of_nat (v+2)-2)) at 1 by lia.
   exact (restore_row _ _ _ _ _ _ (N.of_nat (v+2)) R' E).
Qed.
End lin3e526_stop.

Module lin3e391_narrow.
Import lin3e41_tow lin3e42_fast lin3e288_class lin3e229_hit lin3e271_full lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque hitValue train_cost.
Lemma narrow_value d b c x :
 let P:=dP d in
 LvD d -> RegA P -> 0<=b<=x -> 0<=c -> c<=dM d -> x<=dM d ->
 3<=hitValue P x (Z.of_N (train_cost P b c)) /\
 4*hitValue P x (Z.of_N (train_cost P b c))<=p4 (2*S P+2).
Proof.
 intros P D [R _] B C U V.
 pose proof (max_width d D) as W. fold P in W.
 pose proof (train_price _ b c D (proj1 B) C) as T. fold P in T.
 rewrite T,hit_closed by exact R.
 split;[exact (hit_band _ _ c _ R B ltac:(lia) ltac:(lia))|].
 rewrite p4_eq. unfold hitY.
 replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4) by lia.
 rewrite !Z.pow_add_r by lia. change (4^4) with 256.
 assert (E:4*x<=4^Z.of_nat P) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (4^Z.of_nat P) ltac:(lia) E). nia.
Qed.
End lin3e391_narrow.

Module lin3e247_paid.
Import lin3e93_sweep.
Local Open Scope nat_scope.
Definition paid4 p:=Z.to_nat (p4 p).
Lemma paid4_eq p : Z.of_nat (paid4 p)=p4 p.
Proof. unfold paid4. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
End lin3e247_paid.

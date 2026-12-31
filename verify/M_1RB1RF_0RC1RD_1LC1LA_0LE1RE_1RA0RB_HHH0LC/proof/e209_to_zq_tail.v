(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import d18_to_d26_hand e112_to_e216_room e121_to_e202_path e131_to_f79_base e134_to_i06_rear e136_to_e608_balance
 e137_to_e293_walk e197_to_e356_size e201_to_e203_parent e203_force_to_force e210_to_e690_price e21_to_e196_balance e74_to_e96_ind
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e209_five.
Import lin3e35_kap lin3e93_sweep lin3e197_dash lin3e201_apply lin3e203_ret lin3e203_parent lin3e209_supply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma budgetV n h : (p4 (S (sizeV (t0 n)))<=2*Z.of_nat h)%Z ->
  (2*power (tsize (P0K (S (S n)+2)))<=Z.of_nat h)%Z.
Proof.
 intro H. destruct (sizes n) as (A & B & _). pose proof (lin3e216_room.compare_p4 (tsize (P0K (S (S n)+2))+3) (sizeV (t0 n)) ltac:(unfold tsize,sizeV,wide in *;lia)) as C.
 unfold power. rewrite <-p4_eq. rewrite fourS in H. lia.
Qed.
End lin3e209_five.

Module lin3h03_start.
Import lin3r_rules lin3r_round lin3e35_kap lin3e96_ind lin3e451_pairs lin3e209_five lin3e359_cross lin3e197_dash lin3e201_apply lin3e202_path
 lin3e203_force lin3e203_parent lin3e93_sweep lin3e213_pair lin3d25_train lin3d28_dd lin3h17_parent lin3e216_room.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The two descents supply the gaps of the two rear trains. *)
Definition irr_started n g r src :=
 let ka:=S (S n)+2 in let t:=sizeV (t0 n) in
 exists a h v, (Z.of_nat g-24*p4 t<=Z.of_nat h<=Z.of_nat g)%Z /\
 (p4 (countT ka)<=Z.of_nat a<=64*p4 t)%Z /\
 (p4 (S (countT ka))<=Z.of_nat v<=3*p4 (S (countT ka)))%Z /\
 src -[tm]->+ lin3t_round.CHr (leftFrom ka 5 (Lres (S n))) [2;v] [Tp]
   (openTrain Wide (countT ka-1) a (train Wide t h r)).
Theorem irr_start n gd g r : lin3e200_size.last_gap n gd ->
 lin3e218_space.ample (sizeV (t0 n)) g ->
 irr_started n g r (DthAt (S n) true gd (at_B n g r)).
Proof.
 intros D F. set (ka:=S (S n)+2). set (p:=P0K ka). set (q:=sizeV (t0 n)) in *. assert (K:3<=ka) by (unfold ka;lia).
 destruct (line_exit (S n) true) as (U & k & s & B & O & (M & L) & (_ & Bs) & Run). fold ka p in O,M,Bs,Run.
 destruct (Run gd (at_B n g r)) as (x & d & X & Start & Hold). clear Run. pose proof (four_pos (p-3)) as Z0.
 destruct (irregular_run n gd g (p4 (p-3)) s B _ r d D ltac:(lia) M L Bs F Hold) as (h & y & Hg & (Y1 & Y2) & Die). fold q in Hg,Y1,Y2,Die.
 destruct (sizes n) as (H0 & Q & _). fold ka p in Q. pose proof (compare_p4 (5+p) q ltac:(unfold wide,q,sizeV in *;lia)) as C. rewrite p4plus in C. change (p4 5) with 1024%Z in C.
 pose proof (four_pos p) as Zp. rewrite fourS in Y1.
 destruct (back_to_parent ka 1 U k x y K ltac:(lia) O X ltac:(fold p;rewrite fourS;clear - Y1 C Zp;lia) (leftFrom ka 3 (Lres (S n))) (openTrain Wide (q-1) h r)) as (u & b & Ub & Hb & _ & Back).
 fold p in Ub,Hb. rewrite fourS in Hb.
 destruct (bounded_drop ka 1 b u K (le_n 1) (budgetV n b ltac:(fold q;rewrite fourS;clear - Hb Y1 C Zp;lia)) Ub (leftFrom ka 5 (Lres (S n))) (openTrain Wide (q-1) h r)) as (v & a & V & A1 & A2 & Fall).
 unfold irr_started. cbv zeta. fold ka q. exists a,h,v. split;[exact Hg|]. rewrite fourS in Y2. split;[split;[exact A1|clear - A2 Hb Y2;lia]|]. split;[exact V|].
 eapply progress_trans;[exact (progress_evstep_trans _ _ _ _ Start (evstep_trans _ _ _ _ Die Back))|].
 rewrite (left_pair ka 3) by (lia || (apply lin3e78_old.early_fits;lia)). rewrite <-(open_train Wide q) by (unfold q,sizeV;lia). exact Fall.
Qed.
End lin3h03_start.

Module lin3f81_top.
Import lin3e714_reserve lin3e93_sweep.
Local Opaque lin3e93_sweep.p4.
Lemma p4_nine y : (p4 (y+9)=262144*p4 y)%Z.
Proof. replace (y+9) with (S (S (S (S (S (S (S (S (S y))))))))) by lia. rewrite !lin3e93_sweep.fourS. lia. Qed.
Lemma len_between s e len W G r X kd hd y b :
 lin3e93_sweep.Rep s W G -> lin3f79_pot.Law s len e -> (1<=r)%Z -> (0<=X)%Z -> margin r X kd hd y b e ->
 (Z.of_nat len<=p4 (y+9))%Z.
Proof.
 intros HR L R HX M. destruct (lin3xs6_rel.margin_window r X kd hd y b e R HX M)
   as (H1 & I1 & -> & _ & HH & Win & _).
 destruct s as [[[k0 H0] q0] I0].
 destruct (lin3f79_pot.rep_up _ _ _ _ _ _ HR) as [_ UP].
 pose proof (lin3f79_pot.phi_ge (k0,H0,q0,I0)) as PG. cbn [lin3f79_pot.szS] in PG.
 pose proof (lin3f79_pot.phi_le kd H1 y I1 HH) as PL. unfold lin3f79_pot.Law in L. cbn [lin3f79_pot.ivS] in L.
 pose proof (lin3e93_sweep.four_pos q0). pose proof (lin3e93_sweep.four_pos y). rewrite p4_nine. lia.
Qed.
End lin3f81_top.

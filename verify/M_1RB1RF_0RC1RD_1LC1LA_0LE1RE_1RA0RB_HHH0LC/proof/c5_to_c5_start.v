(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e112_to_e216_room e115_to_e211_gate
 e121_to_e202_path e12_to_e12_place e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e197_to_e356_size e201_to_e203_parent
 e206_to_e618_low e209_to_zq_tail e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit
 e227_to_e373_lift e311_to_e525_entry e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge
 e38_to_e38_fin e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e497_to_i26_chain e53_to_e231_rear e56_to_e84_odd e74_to_e91_irr e74_to_e96_ind
 e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h04_relay.
Import lin3e17_law lin3e216_room lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e216_five lin3e218_return lin3e221_place lin3e92_inv
 lin3e219_cost lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma placed_gap n i m :
 let ka:=S (S n)+2 in
 (3*p4 (lin3e218_return.depth n)<=Z.of_nat m)%Z -> (0<=remT ka i 2)%Z ->
 (2*p4 (lin3e218_return.depth n)<=Z.of_nat (gapAfter ka i 0 m))%Z.
Proof.
 intros ka M T. pose proof (kr_max ka ltac:(unfold ka;lia)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U.
 pose proof (compare_p4 (S (S (S (PK ka)))) (lin3e218_return.depth n)
   ltac:(unfold lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as C.
 rewrite !fourS in C.
 pose proof (four_pos (PK ka)).
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Local Opaque lin3e93_sweep.p4 PK.
End lin3h04_relay.

Module lin3h21_width.
Import lin3r_rules lin3k_phi lin3e35_cst lin3e225_resume lin3e225_path lin3e218_return lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma child_charge n c : c<=4 ->
 let p:=childP n in (-5*Z.of_nat p<=chargeChild p c<=64*p4 (depth n))%Z.
Proof.
 intros C p. assert (Hp:1<=p) by (unfold p,childP;lia).
 split. 2:{
   pose proof (lin3e79_room.KdU_bnd p Hp).
   pose proof (lin3e17_law.LpN_Z p) as D.
   unfold p,childP in D. rewrite <-p4_eq,!fourS in D.
   unfold chargeChild. fold (childP n) in D. fold p in D. lia. }
 unfold chargeChild.
 pose proof (lin3d18_frame.UO_nonneg p _ (2*Lp p-2) (or_intror eq_refl) ltac:(lia)) as U.
 fold (lin3d25_comp.Uout p) in U.
 rewrite <-lin3m2_rcfg.KdF_eq,<-lin3s6_kd.KdC_eq,(lin3e35_cst.KdC_gen p Hp).
 pose proof (lin3e35_cst.kapG_le 1 p) as Kp. lia.
Qed.
End lin3h21_width.

Module lin3i26_open.
Import lin3e38_lvl lin3e39_inst lin3e92_crossz lin3e38_sz lin3e224_cross lin3e38_fin lin3e196_born lin3e205_fall lin3r_rules lin3t_round lin3k_phi
 lin3e17_any lin3b1_jump lin3r20_round lin3e35_cst lin3e17_val lin3e17_law lin3d0_closure lin3e216_room lin3e213_contact lin3e38_lvk
 lin3e213_train lin3e36_res lin3e209_supply lin3e203_ret lin3e36_resK lin3e213_pair lin3e83_law lin3e203_parent lin3e201_apply lin3e216_five lin3e218_space
 lin3e218_zero lin3e218_return lin3e360_pair lin3e360_gap lin3e365_bound lin3e137_cnt lin3e221_loop lin3e92_inv
 lin3h04_relay lin3e224_merge lin3e225_path lin3e225_resume lin3e226_space lin3e20_zone lin3e354_exit lin3e35_kap lin3e9_inv
 lin3e532_budget lin3e93_sweep lin3h21_width lin3r_round lin3d25_train lin3e51_wake lin3e486_front lin3e212_merge lin3c3_marker lin3h03_start lin3e483_join lin3e484_both
 lin3e499_contact lin3e498_band lin3e494_front lin3e221_cross lin3e225_short lin3e225_contact lin3e360_open
 lin3e221_blocks lin3e223_return lin3e223_cycle lin3e224_class lin3e221_place lin3e223_place lin3i26_chain lin3e226_exit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* The ordinary contact proof already supplies the high word and its
   exact width, so it can start the same collision as an opening pair. *)
Theorem high_width_band n d y rho m l Xs X g r :
 let ka:=level n in let q:=qHigh ka in let p:=childP n in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in let L:=highLeft l Xs X in
 highBand ka d -> highPaid ka d rho m ->
 (p4 (lin3e218_return.depth n)<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 (lin3e218_return.depth n))%Z ->
 (196*p4 (lin3e218_return.depth n)<=Z.of_nat g)%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 exists t W h,
 (Z.of_nat (3+t)<=256*p4 q+3)%Z /\ length W=S q /\
 (Ew W=4*value q D+4)%Z /\
 (Z.of_nat g-64*p4 (lin3e218_return.depth n)<=Z.of_nat h<=Z.of_nat g+5*Z.of_nat p)%Z /\
 highState ka l Xs X y (obstruction p g r) rho m -[tm]->+ highReturn p L (3+t) W h r.
Proof.
 intros ka q p D B L U O (Y & T) G.
 pose proof (compare_p4 2 (lin3e218_return.depth n) ltac:(unfold lin3e218_return.depth,sizeV;lia)) as Y4.
 change (p4 2) with 16%Z in Y4.
 destruct (contact_band ka (lin3e218_return.depth n) d y rho m l Xs X (obstruction p g r)
   ltac:(unfold ka,level;lia) (far_scales n) U O ltac:(lia) T) as (R & A).
 split; [exact R|]. fold ka q D in R.
 assert (Q:5<=q) by (unfold q,qHigh,upperP,Pnx;lia).
 assert (P:2<=p) by (unfold p,childP,lin3e218_return.depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ Q) as Z0. rewrite <-p4_eq in Z0.
 pose proof (base_range q) as Z1.
 assert (V:(0<value q D)%Z) by (unfold value;clear - R Z0 Z1;lia).
 destruct A as (W & H & a & Rep & Mass & Eq).
 destruct (collision q (value q D) B p W H a Rep Mass V ltac:(lia))
   as (U0 & t & c & (Len & Val & Size & _ & Cost) & Path).
 pose proof (child_charge n c Cost) as Charge. cbv zeta in Charge. fold p in Charge.
 set (h:=Z.to_nat (Z.of_nat g-chargeChild p c)).
 assert (Price:Z.of_nat h=(Z.of_nat g-chargeChild p c)%Z) by (unfold h;lia).
 exists t,U0,h. split.
 - pose proof (compare_p4 (lin3e218_return.depth n) q ltac:(pose proof (far_scales n);unfold q,ka;lia)).
   pose proof (lin3e500_price.incoming_band ka d y ltac:(unfold ka,level;lia) U ltac:(fold q;lia)) as Z9.
   fold q B in Z9. lia.
 - split; [exact Len|]. split; [exact Val|]. split; [lia|].
   rewrite Eq.
   eapply progress_trans; [exact (Path L g r ltac:(lia))|].
   exact (child_train p U0 (3+t) (g-c) h P ltac:(unfold chargeChild in Price;lia) L r).
Qed.
(* At the irregular opening the first placement has two more rear
   trains. Read the merged register directly and return across both. *)
Theorem opening_pair n b y h l r :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 4<=ka -> 4100<=b -> (Z.of_nat b<=3*p4 (S (countT ka)))%Z ->
 (p4 (countT ka)<=Z.of_nat y<=p4 (height ka))%Z -> slack z h ->
 exists u G, (3*p4 z<=Z.of_nat u<=110*p4 z /\ Z.of_nat h-40*p4 z<=Z.of_nat G<=Z.of_nat h)%Z /\
 placed ka 5 0 (two_in ka 5 l) b (mk6 *> end_train (countT ka) y (mk6 *> end_train (sizeV (t0 n)) h r)) -[tm]->+
 returned ka 7 0 l u (frozen0 z G r).
Proof.
 intros ka z K B Top Y Sl. assert (H:3<=ka) by lia.
 set (p:=countT ka) in *. set (q:=sizeM ka) in *.
 assert (Sizes:10<=p /\ p+3<=q<=3*p).
 { pose proof (PZ ka H). pose proof (lZ ka H). unfold p,q,countT,tsize,sizeM,PEof,PK. lia. }
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Sep. rewrite !fourS in Sep. rewrite fourS in Top.
 pose proof (four_pos p).
 pose proof (early_merge ka 7 0 K ltac:(lia) ltac:(lia)) as Test.
 pose proof (proj2 Test) as Band. change (2+0) with 2 in Band.
 unfold lin3e115_entry.bandR in Band. apply Z.leb_le in Band.
 pose proof (rem_nonneg ka 7 2 H ltac:(lia) ltac:(unfold expOK;lia)) as Lo.
 assert (Hi:(4*remT ka 7 2<=4^Z.of_nat (PK ka))%Z) by lia.
 pose proof (lin3e220_merge.contact_range (PK ka) _ b (lin3e104_cst.szPL ka 0 H) Lo Hi ltac:(lia) ltac:(unfold q,sizeM in *;lia)) as Bounds.
 set (d:=lin3e220_choice.signedM ka 7 2 b).
 change ((p4 q<=2*d /\ 2*d<3*p4 q)%Z) in Bounds.
 assert (Range:(p4 q+2*p4 p<=3*value q d<=5*p4 q)%Z).
 { pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as A. rewrite <-p4_eq in A.
   pose proof (base_range q). unfold value. lia. }
 rewrite split_train by lia.
 set (R:=endpart y (mk6 *> end_train (sizeV (t0 n)) h r)).
 destruct (lin3e368_carry.merge_placed ka 5 0 b l (trainR (dts p) R) K Test B)
   as (rho & m & (I & D & O) & Run).
 set (X:=Z.to_N (amount ka 7)).
 pose proof (lin3e220_merge.paid_register (PK ka) (remT ka 7 2) rho m b (ls l (btoks [X])) (trainR (dts p) R)
   ltac:(lia) I D O) as Reg.
 set (M:=lin3e220_merge.mergedMass (PK ka) (remT ka 7 2) b).
 destruct (run_markers q p d M (ls l (btoks [X])) R _ ltac:(lia)
    (proj2 Sizes) (proj1 Bounds) Reg) as (last & Read & Tail).
 destruct (return_pair n d M y l X h r last Range Y Sl Tail) as ((V & G & U) & Finish).
 exists (count0 z (pairValue n d y) (pairMass n M y)),(residue0 z (pairValue n d y) h).
 split;[split;[split;[exact U|]|exact G]|].
 - pose proof (lin3e220_merge.merged_bound (PK ka) _ b (regP ka H) Lo Hi ltac:(unfold q,sizeM in *;lia)) as C.
   change (Z.of_nat M<=256*p4 q)%Z in C.
   pose proof (compare_p4 (S q) z ltac:(unfold q,z,lin3e218_return.depth,height,ka;lia)) as A. rewrite fourS in A.
   pose proof (compare_p4 (height ka) z ltac:(unfold z,lin3e218_return.depth,ka;lia)).
   apply (lin3e225_return.return_limit z M p (sizeV (t0 n)) y _).
   all: unfold z,p,lin3e218_return.depth,height,ka in *;lia.
 - exact (progress_trans _ _ _ _ Run (evstep_progress_trans _ _ _ _ Read Finish)).
Qed.
(* The front descent costs at most 24·4^t, where t is its size.
   The return costs at most 40·4^z, where z is the larger depth. *)
Theorem prepare n g r src :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 5<=ka -> lin3e218_space.ample z g -> irr_started n g r src ->
 exists m G, (3*p4 z<=Z.of_nat m<=110*p4 z /\ Z.of_nat g-64*p4 z<=Z.of_nat G<=Z.of_nat g)%Z /\
 src -[tm]->+ lin3e494_front.returned ka 7 0 (from_index (S n) 9) m (frozen0 z G r).
Proof.
 intros ka z K5 Room (Y & Hh & v & Hg & (Y0 & Y1) & (Lo & Hi) & Run).
 fold ka in Y0,Y1,Lo,Hi,Run.
 pose proof (compare_p4 (sizeV (t0 n)) z (Nat.le_add_r _ _)) as Cost.
 assert (Sl:lin3e218_space.slack z Hh).
 { unfold lin3e218_space.ample in Room. unfold lin3e218_space.slack. lia. }
 pose proof (lin3e205_pair.first_four ka ltac:(lia)) as J.
 assert (Fund:(64*p4 (baseE ka)<=Z.of_nat v)%Z).
 { pose proof (compare_p4 (S (S (S (baseE ka)))) (S (countT ka))
     ltac:(unfold baseE,countT,tsize;lia)) as T.
   rewrite !fourS in T. rewrite fourS in Lo. lia. }
 assert (N:9<=cntA (S n) false) by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 destruct (first_placement (S n) 5 v ltac:(fold ka;lia) ltac:(fold ka;lia) ltac:(lia) Fund)
   as (b & _ & Ceil & (Lb & _) & Path).
 pose proof (compare_p4 7 (baseE ka) ltac:(pose proof (PZ ka ltac:(lia));unfold baseE;lia)) as Large. change (p4 7) with 16384%Z in Large.
 fold ka in Lb.
 destruct (opening_pair n b Y Hh (from_index (S n) 9) r ltac:(fold ka;lia) ltac:(lia) ltac:(fold ka;lia)
   (conj Y0 Y1) Sl) as (m & G & (U & Cap) & Cont).
 exists m,G. split;[fold z in U,Cap;lia|].
 eapply progress_trans;[exact Run|]. eapply progress_trans;[apply Path|].
 rewrite from_pair by lia. exact Cont.
Qed.
Lemma placed_cap_exp n m :
 let ka:=S (S n)+2 in let z:=lin3e218_return.depth n in
 (Z.of_nat m<=110*p4 z)%Z -> (remT ka 9 2<=8*p4 (PK ka))%Z ->
 (Z.of_nat (gapAfter ka 9 0 m)<=120*p4 z)%Z.
Proof.
 intros ka z M R. assert (K:3<=ka) by (unfold ka;lia).
 pose proof (compare_p4 (S (S (S (PK ka)))) z
   ltac:(unfold z,lin3e218_return.depth,lin3e216_five.height,sizeM,PEof,ka;lia)) as Cp.
 rewrite !fourS in Cp.
 pose proof (four_pos (PK ka)).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U. rewrite <-p4_eq,fourS in U.
 pose proof (PZ ka K) as Pz. pose proof (lin3e38_lvk.p4_lin (PK ka) ltac:(unfold PK;lia)) as Lin. rewrite <-p4_eq in Lin.
 pose proof (KR_K ka K) as Kr.
 unfold gapAfter,expense,fixedCost. change (2+0) with 2. lia.
Qed.
Lemma peel_open n :
 from_index (S n) 9 = lin3e486_front.two_in (level n) 7 (relayStack (level n) 9 (from_index (S n) 25)).
Proof.
 unfold from_index.
 replace (cntA (S n) false-9) with (16+(cntA (S n) false-25))
   by (pose proof (kL_ge (S n));unfold cntA;destruct (Nat.even (S n));lia).
 reflexivity.
Qed.
(* The two losses of 64·4^z and a last descent of at most 16·4^e
   suffice for the entire opening, since z <= e. *)
Theorem open_to_exit n g r src :
 let ka:=S (S n)+2 in let e:=exitSize n in
 5<=ka -> lin3e218_space.ample e g -> irr_started n g r src ->
 exists y b u v,
 (p4 e<=Z.of_nat y<=16*p4 e /\
    Z.of_nat g-144*p4 e<=Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\
 lin3e224_rear.carryData ka 17 2 u v /\
 src -[tm]->+ stackExit n (lin3e225_contact.highLeft (from_index (S n) 25) (stripe ka 23 4) (bigToken u v)) y b r.
Proof.
 intros ka e K5 Big Start.
 set (z:=lin3e218_return.depth n).
 pose proof (compare_p4 z e (proj1 (proj2 (proj2 (exit_scale n))))) as Ze.
 unfold lin3e218_space.ample in Big.
 destruct (prepare n g r src K5 ltac:(unfold lin3e218_space.ample;fold z;lia) Start)
   as (m & G & ((M & Mup) & Gap) & Run).
 fold z in M,Mup,Gap,Run. fold ka in Run.
 assert (K:3<=ka) by (unfold ka;lia).
 assert (Res:(196*p4 z<=Z.of_nat G)%Z) by lia.
 set (R:=frozen0 z G r) in *.
 pose proof (proj1 (early_merge ka 9 0 ltac:(lia) ltac:(lia) ltac:(lia))) as Test.
 pose proof (rem_nonneg ka 9 2 K ltac:(lia) ltac:(unfold expOK;lia)) as Rm.
 pose proof (lin3h04_relay.placed_gap n 9 m M Rm) as Wb. fold ka z in Wb.
 pose proof (placed_cap_exp n m Mup
   (lin3e225_start.small_rem ka 9 K ltac:(unfold lin3e92_inv.expOK;lia) (proj2 (proj2 Test)))) as Wcap. fold ka z in Wcap.
 set (l:=from_index (S n) 25).
 destruct (lin3e227_place.placement ka 7 0 m (relayStack ka 9 l) R ltac:(lia)
   Test (train_funds n m M)) as (_ & Place).
 destruct (open_chain ka 1 (gapAfter ka 9 0 m) l R z ltac:(lia) K5 (deep_upper n) (conj Wb Wcap))
   as (s & x & u & v & rho & aa & _ & C2 & (Ylo & Yup) & Bd & Z0 & Chain).
 cbv zeta in C2,Ylo,Yup,Bd,Z0,Chain.
 set (y:=upperRemainder ka s (cycleRear ka 9 0 (gapAfter ka 9 0 m))) in *.
 set (dd:=balanced ka (remT ka 9 2)) in *.
 destruct (high_width_band n dd y rho aa l (stripe ka 23 4) (bigToken u v) G r Bd Z0 (conj Ylo Yup) Res)
   as (Dd & t & Wd & h & Z9 & Len & Vv & Gh & Run4).
 fold z in Gh.
 assert (Funds:(32*p4 e<=Z.of_nat h)%Z) by lia.
 destruct (exit_width n _ Wd h Dd Len Vv Funds
    (lin3e225_contact.highLeft l (stripe ka 23 4) (bigToken u v)) (3+t) r Z9)
   as (y2 & b2 & End & Token & Price).
 exists y2,b2,u,v. split;[split;[exact Token|fold e in Price;lia]|].
 split;[exact C2|].
 eapply progress_trans;[exact Run|]. rewrite peel_open. change (level n) with ka.
 eapply progress_trans;[exact Place|]. eapply progress_trans;[exact Chain|].
 eapply progress_trans;[exact Run4|exact End].
Qed.
End lin3i26_open.

(* 27 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_c5_start c5_to_f84_kind c5_to_i31_laws c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e112_to_e216_room
 e121_to_e202_path e122_to_i44_rear e134_to_i06_rear e137_to_e293_walk e15_to_e17_bval e197_to_e356_size e201_to_e203_parent e206_to_e618_low e209_to_zq_tail
 e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e311_to_e525_entry e318_to_i23_rows e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e488_to_e607_rise e494_to_h10_route e495_to_e498_short e53_to_e231_rear e556_to_i44_tape e56_to_e84_odd
 e573_to_e601_four e595_to_e595_mass e59_to_f07_parent e623_to_w03_size e687_to_i18_cap e724_to_xv5_poly e726_to_xu2_inst e74_to_e91_irr e74_to_e96_ind
 e764_to_ya6_gone e83_to_e105_model e89_to_e493_accept e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read ex6_to_ex6_row ex6_to_ex6_wave exv_to_exv_dates
 exv_to_exv_law exv_to_zg_exit f57_to_xw7_clock f80_to_zh8_top h17_to_x17_mark h42_to_xg2_three v06_to_x47_face x32_to_yb1_grow5 xe2_to_xy4_adic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation profile := lin3e584_row.profile.

Module lin3x06_young.
Import lin3e224_rear lin3e226_train lin3r_rules lin3e197_span lin3e216_room lin3e221_loop lin3e226_exit lin3e226_space lin3e227_start lin3e231_rear lin3b2_rle
 lin3e25_body lin3e93_sweep lin3e494_front lin3e225_contact lin3e360_open lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem line_start n Fb b y r u x :
 let ka:=level n in
 let left:=highLeft (from_index (S n) Fb 25) (stripe ka 23 4) (bigToken u x) in
 5<=ka -> carryData ka 17 2 u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> lin3e25_body.Fin r ->
 exists Rt dst, tailAt n b r=den Rt 0inf /\ stackExit n left y b r -[tm]->+ dst /\
 lin3h07_young.freeAtT n Fb Rt 0 (zStart ka y) dst.
Proof.
 intros ka left K5 C Y R.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold lin3e226_space.exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 destruct (lin3e231_rear.saved_exact n y b r R) as (Rt & Tl & Z0).
 destruct (lin3e607_rise.first_stripe true n Fb y (lin3e197_span.behind (exitSize n) b r)
   Rt u x K5 C G Z0) as (dst & Run & End).
 exists Rt,dst. exact (conj Tl (conj Run End)).
Qed.
End lin3x06_young.

Module lin3ex6u_c_x06_open.
Import Individual62 lin3r_rules lin3e216_room lin3e36_res lin3e218_space lin3e218_return lin3e221_loop lin3e225_path lin3e226_space lin3e227_start
 lin3e25_body lin3e532_budget lin3e93_sweep lin3h03_start lin3i26_open.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem opened n Fb g res r src :
 let ka:=S (S n)+2 in let e:=exitSize n in
 ka=5 \/ 8<=ka ->
 lin3e25_body.Fin r -> irr_started n Fb g r src ->
 exitSize n<=res -> lin3e218_space.ample res g ->
 exists c y b, src -[tm]->+ c /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\ (16*p4 e<=Z.of_nat b)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\ lin3e532_budget.creditAt res e b /\
 lin3h09_side.irrFar n Fb true e b r 0 (zStart (level n) y) c.
Proof.
 intros ka e K Rf Start Le Am.
 assert (K5:5<=ka) by lia.
 assert (Big:lin3e218_space.ample (exitSize n) g).
 { pose proof (compare_p4 _ _ Le). unfold lin3e218_space.ample in *. clear - Am H;lia. }
 assert (Room:lin3e218_space.ample (lin3e218_return.depth n) g).
 { destruct (exit_scale n) as (_ & _ & Es).
   pose proof (compare_p4 _ _ (proj1 Es)). unfold lin3e218_space.ample in *. clear - Big H;lia. }
 assert (Prep:prepared n Fb g r src).
 { destruct K as [K|K].
   - assert (N:n=1) by (unfold ka in K;lia). subst n. exact (lin3c5_start.prepare5 Fb g r src Room Start).
   - exact (prepare_above n Fb g r src K Room Start). }
 destruct (open_to_exit n Fb g r src K5 Big Prep)
   as (y & b & u & v & Yb & Bb & Ub & Cr & C2 & Go).
 destruct (lin3x06_young.line_start n Fb b y r u v K5 C2 (proj1 Yb) Rf)
   as (Rt & dst & T & Run & Relay).
 exists dst,y,b. split;[exact (progress_trans _ _ _ _ Go Run)|]; split;[exact Yb|]; split;[exact Bb|]; split;[exact Ub|];
   split;[exact (Cr res Le Am)|]; split;[exact Rf|]; exists Rt; exact (conj T Relay).
Qed.
End lin3ex6u_c_x06_open.

Module lin3i28_inst.
Import Znumtheory Zpow_facts lin3e221_loop lin3e226_space lin3e20_zone lin3e223_place lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Lemma farE_up e C J k : 2<=e -> farE e C J<=farE e C (J+k).
Proof.
 intro H. induction k as [|k IH];[rewrite Nat.add_0_r;apply le_n|].
 replace (J+S k) with (S (J+k)) by lia. destruct (farE_mono e C (J+k) H). lia.
Qed.
Lemma band_first n res : 9<=level n -> irrBand n res ->
 exitSize n<=res /\ farX (exitSize n) (Pnx (upperP (level n))) 1+3<=res.
Proof.
 intros K B. unfold irrBand in B. pose proof (exit_ten n) as T.
 assert (H:2<=exitSize n) by lia.
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 2 (level n-6) H) as U.
 replace (2+(level n-6)) with (level n-4) in U by lia.
 destruct (farE_mono (exitSize n) (Pnx (upperP (level n))) 1 H) as (A1 & A2).
 pose proof (farE_up (exitSize n) (Pnx (upperP (level n))) 0 1 H) as U0. change (0+1) with 1 in U0.
 change (farE (exitSize n) (Pnx (upperP (level n))) 0) with (exitSize n) in U0.
 revert B U A1 A2 U0. generalize (farE (exitSize n) (Pnx (upperP (level n))) 1). generalize (farE (exitSize n) (Pnx (upperP (level n))) (level n-4)).
 generalize (farE (exitSize n) (Pnx (upperP (level n))) 2). generalize (farX (exitSize n) (Pnx (upperP (level n))) 1).
 intros. lia.
Qed.
End lin3i28_inst.

Module lin3i40_inst.
Import Znumtheory Zpow_facts lin3e221_loop lin3h22_values lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3h36_four lin3i27_grow lin3i31_tower.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3h22_values.amountAt.
Lemma rect_kc k a b c a' b' c' W (x:nat->Z) U K : rowRect (d3K k a b c) W x U K -> rowRect (d3K k a' b' c') W x U K.
Proof. intro R. exact R. Qed.
Lemma rect_low3 n a b c W U K :
 rowRect (e4 (level n) 0) W (childClock (d3K (level n) 17 17 0) (am (level n) 0)) U K ->
 rowRect (dscG (level n) 0) W
  (childClock (lin3i27_grow.lowD (d3K (level n) a b c) (dscG (level n)) 0) (lin3i27_grow.lowR n (d3K (level n) a b c) (dscG (level n)) 0)) U K.
Proof. intro R. cbn [lin3i27_grow.lowD lin3i27_grow.lowR]. exact R. Qed.
End lin3i40_inst.

Module lin3i43_rows.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e20_zone lin3e41_fin lin3e38_lvl lin3h36_four lin3i27_rect lin3i31_tower.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque kapT lamT.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Lemma pl_mod k i : (PL k (S i) mod 4=0)%nat.
Proof.
 change ((Pnx (PL k i)) mod 4=0)%nat. unfold Pnx. generalize (PL k i). intro x.
 replace (4*x+8)%nat with ((x+2)*4)%nat by lia. apply Nat.Div0.mod_mul.
Qed.
Lemma coord2 k a b c : dlam (d3K k a b c)=lamT 1 /\ dkap (d3K k a b c)=kapT k 1 /\ dP (d3K k a b c)=PL k 2.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coord3 k w : dlam (e4 k w)=lamT 2 /\ dkap (e4 k w)=kapT k 2 /\ dP (e4 k w)=PL k 3.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coordT k j : dlam (rowG k j)=lamT (S (S (S j))) /\ dkap (rowG k j)=kapT k (S (S (S j))) /\ dP (rowG k j)=PL k (S (S (S (S j)))).
Proof.
 split;[exact (lin3i27_rect.row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j)|].
 split;[exact (lin3i40_toll.rowG_kap k j)|exact (row_size k j)].
Qed.
Lemma coordS0 k : dlam (dscG k 0)=lamT 2 /\ dkap (dscG k 0)=kapT k 2 /\ dP (dscG k 0)=PL k 3.
Proof. exact (coord3 k 0). Qed.
Lemma coordSS k j : dlam (dscG k (S j))=lamT (S (S (S j))) /\ dkap (dscG k (S j))=kapT k (S (S (S j))) /\
 dP (dscG k (S j))=PL k (S (S (S (S j)))).
Proof. exact (coordT k j). Qed.
End lin3i43_rows.

Module lin3ex6u_y01h_rows.
Import Znumtheory Zpow_facts lin3e41_tow lin3h30_ladder lin3e39_inst lin3e302_pure lin3e38_lvl lin3h32_line lin3h36_four lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Opaque lamT.
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Definition Uf (Hf qf:nat->nat) (j:nat) : nat := (8+4*Hf j+qf j)%nat.
Definition dt (Hf qf:nat->nat) (j:nat) : nat := (thirdDate (Hf j)+qf j)%nat.
Definition Mf (h2x:nat) (Hf:nat->nat) (j:nat) : nat := match j with O => h2x | S i => Hf i end.
Definition U2 (h2x q2:nat) : nat := (8+4*h2x+q2)%nat.
Definition dt2 (h2x q2:nat) : nat := (thirdDate h2x+q2)%nat.
Definition rowW (ka j:nat) : Z := match j with O => TBL ka | S i => WG ka i end.
End lin3ex6u_y01h_rows.

Module lin3xg2_rows.
(* The rectangles of all rows from the numbers, and what the numbers of one cut row give. The cut numbers are asked for each row. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3e39_inst lin3e27_geo lin3h17_e546_gate lin3h22_values.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3i31_tower.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K kapT lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
(* the chain every kind satisfies: row two under its deadline, every row above at most at its deadline *)
Import lin3ex6u_y01h_rows.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Opaque lin3h22_values.amountAt.
Definition rowChainG (M m h2x q2:nat) (Hf qf:nat->nat) : Prop :=
 (dt2 h2x q2<m)%nat /\ (forall j,(j<=M)%nat -> (dt Hf qf j<=Mf h2x Hf j)%nat).
Section Rows.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation ds := (dscG (level n)).
Hypothesis K : (9<=ka)%nat.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
(* Row three's rectangle is a premise of everything above it. *)

Lemma coords j : dlam (ds j)=lamT (S (S j)) /\ dkap (ds j)=kapT ka (S (S j)) /\ dP (ds j)=PL ka (S (S (S j))).
Proof. destruct j as [|i];[exact (lin3i43_rows.coordS0 ka)|exact (lin3i43_rows.coordSS ka i)]. Qed.
Lemma row_mass j : 16336*rowW ka j=massR ka (S j).
Proof. destruct j as [|i];[exact (lin3x12_line.line_three ka ltac:(clear - K;lia))|exact (lin3x12_line.line_mass ka i ltac:(clear - K;lia))]. Qed.
Lemma base_two : vL lam3 (kap3K ka) (am ka 0)=BL ka.
Proof.
 rewrite (lin3h70_link.amount_price true ka 0 (PeanoNat.Nat.le_trans 5 7 _ ltac:(lia) K7)).
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
 - apply Lim. unfold lin3e549_bounds.callDate. clear. lia.
Qed.
End Rows.
End lin3xg2_rows.

Module lin3xt8_root.
(* The line's root is the regular root with its limit multiplied by 16336, exactly: line_root_mass compares the two start masses. *)
(* The line's root. *)
Local Open Scope Z_scope.
Local Notation startMass := lin3e547_product.startMass.
Theorem line_root_mass k : (4<=k)%nat -> 16336*lin3h68_root.startMassL true k=startMass k.
Proof. intro K. rewrite (lin3h68_root.mass_scale true k K). reflexivity. Qed.
End lin3xt8_root.

Module lin3yb1_date.
(* The line uses a smaller mass. Row zero is the second row. Each
   stopping date is the first price past the ceiling, or the deadline.
   Passing the date to thirdLength gives the next deadline. *)
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation massR := lin3w11_mass.massR.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation threshold := lin3e304_many.threshold.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation Lk := lin3xw3_top.Lk.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3w11_mass.massR.
Definition lSz (k i:nat) : nat := PL k (S (S i)).
Definition lG (k i u a:nat) : Z := (gainAt (lamT (S i)) u a*massR k i)%Z.
Definition lX (k i u a:nat) : Z := ((lG k i u a/16336-kapT k (S i))/(lamT (S i)-1))%Z.
Definition lP (k i u:nat) : Z := lX k i u (u/2).
Definition lCeil (k i:nat) : Z := ((4^Z.of_nat (lSz k i)-(12*Z.of_nat (lSz k i)+16))/4)%Z.
Definition lOk (k i u:nat) : bool := (lP k i u<=?lCeil k i)%Z.
Fixpoint lU (k m i:nat) : nat := match i with 0 => lin3e653_find.boundary_at (lOk k 0) (S m) | S j => lin3e653_find.boundary_at (lOk k (S j)) (thirdLength (lU k m j)) end.
Definition lM (k m i:nat) : nat := match i with 0 => S m | S j => thirdLength (lU k m j) end.
Lemma lU_is k m i : lU k m i=lin3e653_find.boundary_at (lOk k i) (lM k m i). Proof. destruct i as [|i];reflexivity. Qed.

(* order between lX and the masses: no divisibility is needed *)
Theorem x_lt k i u a v : (lX k i u a<v <-> lG k i u a<16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) v)%Z.
Proof.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20)%Z with 1048576%Z in L. unfold lX,lin3e27_geo.vL.
 generalize dependent (lamT (S i)). intros l L. generalize (lG k i u a) (kapT k (S i)). intros g kp.
 pose proof (Z.div_mod g 16336 ltac:(lia)) as E. set (y:=(g/16336)%Z) in *.
 pose proof (Z.div_mod (y-kp) (l-1) ltac:(lia)) as E1. set (x:=((y-kp)/(l-1))%Z) in *. clearbody x y.
 split;intro H.
 - assert (A:((l-1)*(x+1)<=(l-1)*v)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
 - destruct (Z_lt_ge_dec x v) as [G|G];[exact G|exfalso]. assert (A:((l-1)*v<=(l-1)*x)%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
Theorem ok_mass k i u : lOk k i u=true <-> (lG k i u (u/2)<16336*threshold k (S i))%Z.
Proof.
 unfold lOk,lP. rewrite Z.leb_le. rewrite <-Z.lt_succ_r. rewrite x_lt. unfold threshold. cbv zeta. unfold lCeil,lSz,Z.succ. reflexivity.
Qed.
Theorem date_line k m i : lU k m i<=lM k m i /\ (lU k m i=lM k m i \/ (lCeil k i<lP k i (lU k m i))%Z) /\ forall u,u<lU k m i -> lOk k i u=true.
Proof.
 rewrite lU_is. destruct (lin3e653_find.boundary_spec (lOk k i) (lM k m i)) as (A & B & C). split;[exact A|]. split;[|exact C].
 destruct B as [B|B];[left;exact B|right]. unfold lOk in B at 1. apply Z.leb_gt in B. exact B.
Qed.

Section Top.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Definition NatLowL : Prop := Lk (k-5)<=S m /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> lOk k j h=true.
Lemma date_ge i L : L<=D i -> (forall h,h<L -> lOk k i h=true) -> L<=U i.
Proof.
 intros A H. destruct (date_line k m i) as (_ & E & _). destruct (le_lt_dec L (U i)) as [G|G];[exact G|exfalso].
 destruct E as [E|E];[lia|]. specialize (H _ G). unfold lOk in H. apply Z.leb_le in H. lia.
Qed.
Lemma date_most i h : lOk k i h=false -> U i<=h.
Proof.
 intro H. destruct (date_line k m i) as (_ & _ & B). destruct (le_lt_dec (U i) h) as [G|G];[exact G|exfalso]. rewrite (B h G) in H. discriminate H.
Qed.
Lemma date_dead i : U i<=D i. Proof. exact (proj1 (date_line k m i)). Qed.
Lemma dead_S i : D (S i)=thirdLength (U i). Proof. reflexivity. Qed.
Theorem low_line : NatLowL -> forall i,i+5<=k -> Lk (k-5-i)<=U i.
Proof.
 intros (R0 & Lw). apply (lin3xw3_top.lift_bounds k U D dead_S R0).
 intros i I H. exact (date_ge i _ H (Lw i I)).
Qed.
Theorem low_top : 49<=U (k-5) -> forall i,i+5<=k -> 52*4^(k-5-i)<=U i+3.
Proof. exact (lin3xw7_clock.from_last k U (fun i=>date_dead (S i))). Qed.
End Top.

(* a date as index and slot *)
Definition sl (u:nat) : nat := (u-9) mod 4.
Lemma split_date u : 9<=u -> u=lin3e565_seed.thirdDate (thirdLength u)+sl u /\ sl u<=3.
Proof.
 intro H. unfold lin3e565_seed.thirdDate,thirdLength,sl. pose proof (Nat.div_mod_eq (u-9) 4). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia.
Qed.

(* Split each line date into the number of turns and the remainder. *)
Section Shape.
Variables (k m:nat).
Local Notation U := (lU k m).
Local Notation D := (lM k m).
Local Notation M := (k-6).
Definition h2 : nat := thirdLength (U 0).
Definition s2 : nat := sl (U 0).
Definition hf (j:nat) : nat := thirdLength (U (S j)).
Definition sf (j:nat) : nat := sl (U (S j)).
Hypothesis K : 9<=k.
Hypothesis Tp : U (k-5)=49.
Lemma low49 i : i+5<=k -> 49<=U i.
Proof.
 intro I.
 exact (lin3xw7_clock.date_low k (S i) _ (lin3xw7_clock.at_row k i _ (low_top k m ltac:(lia) i I))).
Qed.
Lemma two_date : dt2 h2 s2=U 0.
Proof. pose proof (low49 0 ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U 0) ltac:(lia)))). Qed.
Lemma row_date j : j<=M -> dt hf sf j=U (S j).
Proof. intro J. pose proof (low49 (S j) ltac:(lia)) as A. exact (eq_sym (proj1 (split_date (U (S j)) ltac:(lia)))). Qed.
Lemma row_dead j : Mf h2 hf j=D (S j). Proof. destruct j as [|j];reflexivity. Qed.
Lemma top_index : hf M=10.
Proof. unfold hf. replace (S M) with (k-5) by lia. rewrite Tp. reflexivity. Qed.
End Shape.
End lin3yb1_date.

Module lin3xy1_rect.
(* The rectangles of the line's rows with the marker bound u/2 at the row's last date u = 8+4h+q. *)
Import Znumtheory Zpow_facts lin3e9_unit lin3e221_loop lin3e41_tow lin3h30_ladder lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3h32_line lin3h32_rows lin3h36_four lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Opaque lamT.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Import lin3ex6u_y01h_rows.
Local Notation massR := lin3w11_mass.massR.
Local Notation rowChainG := lin3xg2_rows.rowChainG.
Local Opaque lin3h22_values.amountAt.
Definition KU (Hf qf:nat->nat) (j:nat) : nat := (Uf Hf qf j/2)%nat.
Lemma price_test k i u a W : 16336*W=massR k i ->
 lin3yb1_date.lG k i u a<16336*threshold k (S i) -> gainAt (lamT (S i)) u a*W<threshold k (S i).
Proof.
 intros E H. unfold lin3yb1_date.lG in H. rewrite <-E in H.
 revert H. generalize (gainAt (lamT (S i)) u a) (threshold k (S i)). clear. intros g t H.
 replace (g*(16336*W)) with (16336*(g*W)) in H by ring. lia.
Qed.
Section Rows.
Variables (n M m h2x q2:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Uj := (Uf Hf qf).
Local Notation Kj := (KU Hf qf).
Local Notation Uu := (U2 h2x q2).
Local Notation Kk := (U2 h2x q2/2)%nat.
Hypothesis K : (9<=ka)%nat.
Hypothesis EM : (M+5<=ka)%nat.
Hypothesis Lim : forall Q,(Q<=4*m+11)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Ch : rowChainG M m h2x q2 Hf qf.
Lemma K7 : (7<=ka)%nat. Proof. clear - K. lia. Qed.
Lemma kuj j : (Kj j<=Uj j)%nat. Proof. unfold KU. apply Nat.Div0.div_le_upper_bound. lia. Qed.
Lemma kuu : (Kk<=Uu)%nat. Proof. apply Nat.Div0.div_le_upper_bound. lia. Qed.
(* A row with a successor has room for the two initial blocks. *)
Lemma room j : (j<M)%nat -> (12<=Uj j)%nat /\ (6<=Kj j)%nat.
Proof.
 intro J. pose proof (proj2 Ch (S j) J) as D. cbn [Mf] in D. unfold dt,thirdDate in D.
 unfold KU,Uf. clear - D. split;[lia|apply Nat.div_le_lower_bound;lia].
Qed.
(* the price one date before the date, at the row's own marker u/2, is at most the ceiling (this is what the date means: lin3yb1_date.date_line): every table index *)
Hypothesis Px2 : lin3yb1_date.lG ka 0 Uu Kk<16336*threshold ka 1.
Hypothesis Px : forall j,(j<=M)%nat -> lin3yb1_date.lG ka (S j) (Uj j) (Kj j)<16336*threshold ka (S (S j)).
Theorem rect_two : rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) Uu Kk.
Proof.
 apply (lin3x12_v_i40_rows.two_rectU ka Uu Kk ltac:(clear - K;lia));[|exact kuu|].
 - intros u Hu. apply Lim. unfold lin3e549_bounds.callDate. pose proof (proj1 Ch) as D. unfold dt2,thirdDate in D. unfold U2 in Hu. clear - Hu D. lia.
 - rewrite lam3_T. exact (price_test ka 0 Uu Kk (BL ka) (lin3x12_line.line_two ka K7) Px2).
Qed.
Theorem Three : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (Uj 0) (Kj 0).
Proof.
 pose proof (proj2 Ch 0%nat (Nat.le_0_l _)) as D. cbn [Mf] in D. unfold dt,thirdDate in D.
 pose proof (price_test ka 1 (Uj 0) (Kj 0) _ (lin3x12_line.line_three ka ltac:(clear - K;lia)) (Px 0%nat (Nat.le_0_l _))) as T3.
 apply (lin3xg2_three.three_clock12 ka 0 Uu Kk (Uj 0) (Kj 0) ltac:(clear - K;lia) rect_two);[..|exact (kuj 0)|exact T3];unfold U2;clear - D;[lia|apply Nat.div_le_lower_bound;lia].
Qed.
Local Notation x0 := (childClock (e4 ka 0) (childClock (d3K ka 17 17 0) (am ka 0) 0%nat)).
Local Notation rowG := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation XG := (XT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) x0).
Lemma price_at j : (j<M)%nat ->
 gainAt (lamT (S (S (S j)))) (Uj (S j)) (Kj (S j))*WG ka j<threshold ka (S (S (S j))).
Proof. intro J. exact (price_test ka (S (S j)) (Uj (S j)) (Kj (S j)) (WG ka j) (lin3x12_line.line_mass ka j ltac:(clear - K;lia)) (Px (S j) J)). Qed.
Lemma tower j : (j<M)%nat -> rowRect (rowG j) (WG ka j) (XG j) (Uj (S j)) (Kj (S j)).
Proof.
 pose proof K7 as K7'. induction j as [|j IH];intro J.
 - destruct (room 0 ltac:(clear - J;lia)) as (HU & HK).
   exact (lin3xk4_tight.four_tightX ka 0 0 0 0 (lin3h30_ladder.coefAt 4 1) _ (Uj 0) (Kj 0) (Uj 1) (Kj 1)
     K Three (lin3x34_cap.deep_unit 4 1 ltac:(clear;lia) ltac:(clear;lia)) (kuj 1) (price_at 0 ltac:(clear - J;lia)) HU HK).
 - destruct (room (S j) ltac:(clear - J;lia)) as (HU & HK). specialize (IH ltac:(clear - J;lia)).
   destruct (row_shape ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j) as (cc & h & a & b & w & Es).
   pose proof (lin3ex6_next.carried_chain ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 ka) ltac:(clear - K7';lia) (lin3ex6_next.carried_first ka 0 ltac:(clear - K7';lia)) (S j)) as D1.
   rewrite Nat.add_succ_r in D1. cbn [lin3i27_rect.WT] in D1.
   pose proof (price_at (S j) ltac:(clear - J;lia)) as T.
   pose proof (lin3xk4_tight.next_tightX ka (2+j) cc h a b w 0 0 0 (WG ka j) (XG j) (Uj (S j)) (Kj (S j)) (Uj (S (S j))) (Kj (S (S j)))) as N.
   cbv zeta in N. rewrite <-Es in N. change (lin3h51_adm.towerD ka (S (2+j)) 0 0 0) with (rowG (S j)) in N.
   exact (N ltac:(clear - K7';lia) ltac:(clear - J EM;lia) IH (kuj (S (S j))) T D1 HU HK).
Qed.
Theorem rects_tight j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (Uj j) (Kj j).
Proof.
 intro J. destruct j as [|i].
 - unfold rowW. rewrite <-unit_three. exact (lin3i40_inst.rect_low3 n 80 80 0 _ _ _ Three).
 - pose proof (tower i ltac:(clear - J;lia)) as R. rewrite (lin3i31_tower.clock_eq n 80 80 0 i) in R. exact R.
Qed.
Theorem rect_twod : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) Uu Kk.
Proof. exact (lin3i40_inst.rect_kc ka 17 17 0 80 80 0 _ _ _ _ rect_two). Qed.
(* The rectangles up to the date before each line row. *)
Theorem rects j : (j<=M)%nat -> rowRect (ds j) (rowW ka j) (xs j) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Proof. exact (rects_tight j). Qed.
Theorem rect_down : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Proof. exact rect_twod. Qed.
End Rows.
End lin3xy1_rect.

Module lin3xy9_top.
(* Dividing a row's mass by 16336 preserves the lower bound on
   its stopping date. The final price still crosses the threshold
   even with that factor. *)
(* a threshold is under 2 lambda tops, and positive *)
Import lin3e39_inst.
Local Open Scope Z_scope.
Local Notation PL := lin3e38_lvl.PL.
Local Notation threshold := lin3e304_many.threshold.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Opaque lamT kapT.
Lemma thr_range k j : (7<=k)%nat -> 0<threshold k (S j)<=2*(lamT (S j)*4^Z.of_nat (PL k (S (S j)))).
Proof.
 intro K. pose proof (lin3e305_room.threshold_room k (S j) ltac:(lia)) as L.
 pose proof (lin3e311_kappa.threshold_bound k (S j)
   (lin3i23_rows.all_constant k (S j) ltac:(lia))) as H.
 split;[lia|exact H].
Qed.
(* The final date is forced directly by its own price. *)
Theorem last_line k m : (7<=k)%nat -> lin3yb1_date.NatLowL k m ->
 lin3yb1_date.lU k m (k-5)=49%nat.
Proof.
 intros K Low. set (j:=(k-5)%nat).
 apply Nat.le_antisymm.
 2:{ pose proof (lin3yb1_date.low_line k m Low j ltac:(unfold j;lia)) as L.
     replace (k-5-j)%nat with 0%nat in L by (unfold j;lia). exact L. }
 apply (lin3yb1_date.date_most k m j 49).
 destruct (lin3yb1_date.lOk k j 49) eqn:E;[exfalso|reflexivity].
 apply lin3yb1_date.ok_mass in E. unfold lin3yb1_date.lG in E.
 pose proof (lin3xw9_base.high_last_light j) as H.
 replace (j+5)%nat with k in H by (unfold j;lia).
 pose proof (lin3w11_rows.mass_low k j 49 (49/2) _ ltac:(lia) H) as Mass.
 pose proof (thr_range k j K) as (T0 & T). clear - E Mass T0 T. lia.
Qed.
(* A lighter row is under its ceiling whenever the pinch row is *)
Theorem ok_light k j h : (7<=k)%nat -> (j+4<=k)%nat -> rowPrice (rD k j) (rR k j) h<=lin3e41_tow.dM (rD k j) -> lin3yb1_date.lOk k j h=true.
Proof.
 intros K J H. apply lin3yb1_date.ok_mass. unfold lin3yb1_date.lG. pose proof (thr_range k j K) as (T0 & _).
 pose proof (lin3exv_rows.row_mass_at k j _ _ h (h/2) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J) ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E. change (lin3e573_order.valueAt (rD k j) (rR k j) h (h/2)) with (rowPrice (rD k j) (rR k j) h) in E.
 rewrite <-E. rewrite (lin3xu0_row.row_ceiling k j (PeanoNat.Nat.lt_le_incl _ _ K)),(lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) in H. unfold lin3e586_gain.ceiling in H.
 assert (A:(lamT (S j)-1)*rowPrice (rD k j) (rR k j) h+kapT k (S j)<threshold k (S j)).
 { unfold threshold,lin3e27_geo.vL. cbv zeta. pose proof (lin3w11_mass.lam_big (S j)) as L. revert H L. generalize (lamT (S j)) (kapT k (S j)) (rowPrice (rD k j) (rR k j) h) ((4^Z.of_nat (PL k (S (S j)))-(12*Z.of_nat (PL k (S (S j)))+16))/4). clear. intros l kp p c H L. nia. }
 lia.
Qed.
Lemma dead_order k : (8<=k)%nat -> (lin3xu0_row.rM k 0<=S (lin3yb1_own.rootM k))%nat.
Proof.
 intro K. change (lin3xu0_row.rM k 0) with (S ((lin3e671_law.rootDate k-12)/4))%nat.
 apply le_n_S. unfold lin3yb1_own.rootM. apply Nat.Div0.div_le_mono.
 pose proof (lin3h68_root.date_window true k ltac:(lia)) as W. unfold lin3yb1_own.rootC. lia.
Qed.
Lemma dead_line k : (8<=k)%nat -> (lin3xw3_top.Lk (k-5)<=S (lin3yb1_own.rootM k))%nat.
Proof.
 intro K. exact (Nat.le_trans _ _ _ (proj1 (lin3xw3_low.natlow k ltac:(lia))) (dead_order k K)).
Qed.
Theorem low_natural k : (8<=k)%nat -> lin3yb1_date.NatLowL k (lin3yb1_own.rootM k).
Proof.
 intro K. split;[exact (dead_line k K)|]. intros j J h H. exact (ok_light k j h ltac:(lia) ltac:(lia) (proj2 (lin3xw3_low.natlow k ltac:(lia)) j J h H)).
Qed.
(* Failure of the lighter test gives an upper bound for either date. *)
Theorem row_most k j h : (7<=k)%nat -> (j+4<=k)%nat -> lin3yb1_date.lOk k j h=false ->
 (lin3xu0_row.rU k j<=h)%nat.
Proof.
 intros K J F. unfold lin3xu0_row.rU. apply lin3xw3_top.limit_most.
 apply Z.lt_nge. intro P. rewrite (ok_light k j h K J P) in F. discriminate.
Qed.
End lin3xy9_top.

Module lin3xy1_tower.
(* The same geometric price bound applies from row two through
   the last slot and the ten calls immediately above it. *)
Import lin3e221_loop lin3e41_tow lin3e39_inst lin3e41_fin lin3h32_rows lin3i27_grow lin3i27_rect lin3i31_tower lin3i33_ten lin3i34_ten.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Opaque lin3h22_values.amountAt.
Definition steadyH (M j:nat) : nat := match M-j with 0 => 0 | S e => 13*4^e-3 end.
Definition steadyQ (M j:nat) : nat := match M-j with 0 => 1 | S _ => 0 end.
Lemma res_row ka j : 7<=ka -> forall y:Z, ((dlam (lin3i31_tower.dscG ka (S j))*y+dkap (lin3i31_tower.dscG ka (S j))) mod 4=3)%Z.
Proof.
 intros K y. cbn [lin3i31_tower.dscG].
 match goal with |- context[lin3i27_rect.rowT ?a ?b ?c ?d ?e ?f ?g ?h ?i ?k j] =>
   destruct (lin3i27_rect.row_shape a b c d e f g h i k j) as (c0 & h0 & a0 & b0 & w0 & E);rewrite E end.
 unfold lin3e267_class.descriptor. cbn [dlam dkap]. exact (lin3e735_plain.tier_residue ka _ ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K))) y).
Qed.
Lemma pow1 e : 1<=4^e. Proof. pose proof (Nat.pow_nonzero 4 e ltac:(discriminate)). lia. Qed.
Lemma steady_size M j : lin3ex6u_y01h_rows.Uf (steadyH M) (steadyQ M) j=13*4^(M-j)-4.
Proof. unfold lin3ex6u_y01h_rows.Uf,steadyH,steadyQ. destruct (M-j) as [|e];[reflexivity|]. rewrite Nat.pow_succ_r'. pose proof (pow1 e). lia. Qed.
Lemma lk_call e : 3<=e -> 208*4^e+48<lin3xw3_top.Lk (S e).
Proof.
 intro E. unfold lin3xw3_top.Lk. pose proof (lin3xw3_top.scaled (S (S e))) as B.
 rewrite !Nat.pow_succ_r' in B. pose proof (Nat.pow_le_mono_r 4 3 e ltac:(lia) E) as A.
 change (4^3) with 64 in A. lia.
Qed.
(* Rounding down to the simpler tower schedule keeps every price safe. *)
Lemma steady_ok k i : 9<=k -> i+4<=k -> lin3yb1_date.lOk k i (13*4^(k-4-i)-4)=true.
Proof.
 intros K I. apply (lin3xy9_top.ok_light k i _ ltac:(lia) I).
 apply (lin3xu0_row.row_safe k i _ ltac:(lia) I (lin3xw7_top.safe_depth k i I)).
 unfold lin3xw3_top.dateFloor. lia.
Qed.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K (level n) kc jc kk).
Local Notation H := (steadyH (level n-5)).
Local Notation Q := (steadyQ (level n-5)).
Hypothesis K : 9<=ka.
Let m := 212*4^(ka-6)-3.
Let h2x := 52*4^(ka-6)+10.
Lemma lim q : q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka q.
Proof. intro Hq. pose proof (t_big ka K) as T. apply (lin3i34_line.root_wide ka q K). unfold m in Hq. lia. Qed.
Lemma chain : lin3xg2_rows.rowChainG (ka-5) m h2x 0 H Q.
Proof.
 pose proof (t_big ka K) as T. assert (E5:4^(ka-5)=4*4^(ka-6)) by (replace (ka-5) with (S (ka-6)) by lia;apply Nat.pow_succ_r').
 unfold lin3xg2_rows.rowChainG,lin3ex6u_y01h_rows.dt2,lin3ex6u_y01h_rows.dt,lin3e565_seed.thirdDate,h2x,m. split;[lia|].
 intros i I. assert (D:9+4*H i+Q i=13*4^(ka-5-i)-3).
 { pose proof (steady_size (ka-5) i) as S. unfold lin3ex6u_y01h_rows.Uf in S. pose proof (pow1 (ka-5-i)). lia. }
 rewrite D. destruct i as [|i];cbn [lin3ex6u_y01h_rows.Mf];[rewrite Nat.sub_0_r;lia|]. unfold steadyH. replace (ka-5-i) with (S (ka-5-S i)) by lia. lia.
Qed.
Lemma px2 : (lin3yb1_date.lG ka 0 (lin3ex6u_y01h_rows.U2 h2x 0) (lin3ex6u_y01h_rows.U2 h2x 0/2)<16336*lin3e304_many.threshold ka 1)%Z.
Proof.
 apply lin3yb1_date.ok_mass. apply (proj2 (lin3xy9_top.low_natural ka ltac:(lia)) 0 ltac:(lia)). pose proof (lk_call (ka-6) ltac:(lia)) as L.
 replace (S (ka-6)) with (ka-5-0) in L by lia. unfold lin3ex6u_y01h_rows.U2,h2x. lia.
Qed.
Lemma px i : i<=ka-5 -> (lin3yb1_date.lG ka (S i) (lin3ex6u_y01h_rows.Uf H Q i) (lin3xy1_rect.KU H Q i)<16336*lin3e304_many.threshold ka (S (S i)))%Z.
Proof. intro I. unfold lin3xy1_rect.KU. apply lin3yb1_date.ok_mass. rewrite steady_size. replace (ka-5-i) with (ka-4-S i) by lia. exact (steady_ok ka (S i) K ltac:(lia)). Qed.
(* the call row *)
Theorem two_wide : rowRect d2 (W2 ka) (fun u=>@lin3h22_values.amountAt true ka u) (208*4^(ka-6)+48) (104*4^(ka-6)+24).
Proof.
 pose proof (lin3xy1_rect.rect_two n (ka-5) m h2x 0 H Q K ltac:(lia) lim chain px2) as R. unfold lin3ex6u_y01h_rows.U2,h2x in R.
 replace (8+4*(52*4^(ka-6)+10)+0) with ((104*4^(ka-6)+24)*2) in R by lia. rewrite Nat.div_mul in R by discriminate.
 replace ((104*4^(ka-6)+24)*2) with (208*4^(ka-6)+48) in R by lia. exact R.
Qed.
Theorem line_ten h N : h+N+2<=52*4^(ka-6) -> lin3i27_life.lineOK n d2 (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) h N.
Proof.
 intro B. unfold lin3i27_life.lineOK. cbv zeta. split;[lia|]. split.
 { intros q Hq. apply lin3i34_line.room_wide;[pose proof K;unfold level in *;lia|]. replace (n-2) with (ka-6) by (unfold level;lia). unfold lin3e565_seed.thirdDate in Hq. lia. }
 split;[apply (lin3i34_line.root_wide ka _ K);unfold lin3e565_seed.thirdDate;lia|]. split;[reflexivity|]. split;[exact two_wide|]. lia.
Qed.
(* the rows *)
Theorem rows_steady j : j<=ka-5 ->
 rowRect (dscG ka j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lowD d2 (dscG ka) j) (lowR n d2 (dscG ka) j)) (13*4^(ka-5-j)-4) ((13*4^(ka-5-j)-4)/2).
Proof.
 intro J.
 destruct j as [|i].
 - pose proof (lin3xy1_rect.Three n (ka-5) m h2x 0 H Q K ltac:(lia) lim chain px2 px) as R. unfold lin3xy1_rect.KU in R. rewrite steady_size in R.
   unfold lin3ex6u_y01h_rows.rowW. rewrite <-lin3i40_rows.unit_three. exact (lin3i40_inst.rect_low3 n kc jc kk _ _ _ R).
 - pose proof (lin3xy1_rect.tower n (ka-5) m h2x 0 H Q K ltac:(lia) lim chain px2 px i ltac:(lia)) as R. unfold lin3xy1_rect.KU in R. rewrite steady_size in R.
   rewrite (clock_eq n kc jc kk i) in R. exact R.
Qed.
(* Each earlier stack fits in the same sequence of rectangles. *)
Theorem tower_ok a : a<=ka-5 -> lin3ex6u_c_i27_grow.towerOK n d2 (dscG ka) a.
Proof.
 intro Hm. apply (lin3ex6u_c_i27_grow.tower_rects n d2 (dscG ka) a);[|reflexivity].
 intros i c E. split;[exact (dsc_size ka i)|]. split.
 - intro u. destruct i as [|i].
   + exact (lin3ex6u_c_h50_bridge.clock_link d2 (dscG ka 0) _ u
       (ch34_K ka kc jc kk (ka+9) (S (ka+9)) 0 ltac:(lia))).
   + exact (lin3ex6u_c_h50_bridge.clock_link (dscG ka i) (dscG ka (S i)) _ u
       (dsc_chain ka i K ltac:(lia))).
 - do 3 eexists. split;[exact (rows_steady i ltac:(lia))|].
   pose proof (Nat.pow_le_mono_r 4 c (ka-5-i) ltac:(lia) ltac:(lia)).
   split;[lia|]. apply Nat.div_le_mono;lia.
Qed.
Theorem tower_ten : lin3i33_ten.towerTen n d2 (dscG ka) (S (ka-6)).
Proof. split;[apply tower_ok;lia|exact (res_row ka (ka-6) ltac:(lia))]. Qed.
End Rows.
End lin3xy1_tower.

Module lin3i41_tenc.
Import lin3e83_law Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e226_space lin3e39_inst
 lin3e20_zone lin3e223_place lin3e41_fin lin3h32_rows lin3i27_grow lin3i31_tower lin3i34_ten lin3i25_sizes lin3i25_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Section Rows.
Variables (n kc jc kk:nat).
Local Notation ka := (level n).
Local Notation d2 := (d3K ka kc jc kk).
Local Notation C := (Pnx (lin3e223_place.upperP ka)).
Theorem ten_closedF FbN res fc m0 y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=(ka-6)%nat in let f:=farX (exitSize n) C (ka-4) in let e1:=(2+v+f)%nat in
 (9<=ka)%nat -> (m0<=ka-6)%nat ->
 creditAt res (exitSize n) fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> lin3e249_guard.scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 gapOK n fc m0 y ->
 (2*rowP C (S (S M))+9<=e1)%nat -> (e1+5<=rowP C (S (S (S M))))%nat ->
 irrGrown n d2 (dscG ka) FbN (lin3f07_parent.endTail st) m0 y mid ->
 exists dst, mid -[tm]->+ dst /\ lin3i41_tenf.irrTenF n d2 (dscG ka) FbN (S M) kd e1 dst.
Proof.
 intros M f e1 K Hm Cr Band Top K5 Mg Kn GO He1 He2 G.
 pose proof (t_big ka ltac:(lia)) as T.
 apply (lin3i41_tenf.irr_grown_tenF n d2 (W2 ka) (208*4^(ka-6)+48) (104*4^(ka-6)+24) (dscG ka) FbN res fc m0 y mid v r0 X kd hd bb st
   ltac:(clear - K;lia) Hm).
 - intros i Hi. split;[|exact (lin3xy1_tower.tower_ok n kc jc kk K i ltac:(lia))].
   apply (lin3xy1_tower.line_ten n kc jc kk K).
   pose proof (Nat.pow_le_mono_r 4 i (ka-6) ltac:(lia) ltac:(lia)) as Pi. lia.
 - apply (lin3xy1_tower.line_ten n kc jc kk K). lia.
 - exact (lin3xy1_tower.tower_ok n kc jc kk K (ka-6)%nat ltac:(lia)).
 - exact (lin3xy1_tower.tower_ten n kc jc kk K).
 - pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as B. unfold lin3e83_law.pK in B. lia.
 - exact Cr.
 - exact Band.
 - exact Top.
 - exact K5.
 - exact Mg.
 - exact Kn.
 - exact GO.
 - exact (regA_row ka _ ltac:(lia)).
 - exact He1.
 - exact He2.
 - exact G.
Qed.
End Rows.
End lin3i41_tenc.

Module lin3x06_line.
Import Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e203_parent lin3e221_loop lin3e218_return lin3e532_budget lin3e226_space lin3e201_apply
 lin3h12_join lin3e20_zone lin3e223_place lin3e41_fin lin3i25_sizes lin3i25_band lin3i28_inst lin3i31_tower.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation handFacts := lin3v17_lopen.handFacts.
Definition lineFb n :=
 Z.to_N (lin3e91_irr.Fb1I (S (S n)) (lin3e72_ind.seqL (S n))
  (lin3e96_ind.Fb0of n (lin3e112_join.aEBN n (lin3e91_chain.Fb1R n))) (lin3e17_val.dtsN (S (lin3e112_cls.qE n)))).
Theorem start_line n Pr res dst0 :
 let ka:=level n in let e:=exitSize n in
 Nat.even n=false -> (ka=5 \/ 8<=ka) -> e<=res ->
 lin3f85_top.endStateM n Pr res dst0 ->
 exists kd hd y0 st r X b0 c y b, Pr kd hd y0 /\
  lin3e714_reserve.margin r X kd hd y0 b0 st /\
  (Z.of_nat b<lin3e93_sweep.p4 (y0+12))%Z /\
  dst0 -[tm]->+ c /\ (lin3e93_sweep.p4 e<=Z.of_nat y<=16*lin3e93_sweep.p4 e)%Z /\
  creditAt res e b /\
  lin3h09_side.irrFar n (lineFb n) true e b (lin3f07_parent.endTail st) 0 (lin3e227_start.zStart ka y) c.
Proof.
 intros ka e Odd Op Le End.
 destruct End as (G & gd & st & r & X & kd & hd & y0 & b0 & Eg & -> & F & Am & R & Hg & Mg & HP).
 pose proof (proj1 (lin3e201_apply.sizes n)) as T20.
 assert (Sz:lin3e203_parent.sizeV (lin3e201_apply.t0 n)<=res).
 { pose proof (proj2 (proj2 (lin3e226_space.exit_scale n))) as D. unfold lin3e218_return.depth in D. lia. }
 destruct (lin3h12_join.ample_room (lin3e201_apply.t0 n) res G T20 Sz Am) as (Need & Room).
 pose proof (lin3h03_start.irr_start n (lin3e91_chain.Fb1R n) (lineFb n) gd G (lin3f07_parent.endTail st) Odd Eg Need Room) as Start.
 destruct (lin3ex6u_c_x06_open.opened n _ G res _ _ Op F Start Le Am)
   as (c & y & b & R1 & Yb & Bb & Ub & Cr & Far).
 exists kd,hd,y0,st,r,X. exists b0,c,y,b. split;[exact HP|]. split;[exact Mg|].
 split;[|exact (conj R1 (conj Yb (conj Cr Far)))].
 pose proof (proj1 (proj2 (proj2 (lin3e226_space.exit_scale n)))) as D.
 fold e in D. unfold lin3e225_path.childP in Ub.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat y0) ltac:(lia) ltac:(lia)) as P.
 rewrite <-lin3e93_sweep.p4_eq in P.
 replace (y0+12) with (S (S (S (y0+9)))) by lia.
 rewrite !lin3f77_gap.p4_next. rewrite lin3f81_top.p4_nine in Hg |- *.
 clear -Le D R Hg Ub P. lia.
Qed.
Theorem line_open_ten26 n j z (res:nat) (dst0:Q*tape) :
 let ka:=level n in let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in
 let M:=ka-6 in let f:=farX e C (ka-4) in
 Nat.even n=false -> 9<=ka -> irrBand n res ->
 ka=z+7 -> lin3f85_top.endStateM n (handFacts n z) res dst0 ->
 exists (FbN:N) kd v (dst:Q*tape),dst0 -[tm]->+ dst /\ lin3v17_lsize.handWin n z v /\
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN (S M) kd (2+v+f) dst.
Proof.
 intros ka e C M f Odd K Band Kz End.
 pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 destruct (band_first n res ltac:(clear - K T ka;lia) Band) as (Le & Fit).
 destruct (start_line n _ res dst0 Odd ltac:(lia) Le End)
   as (kd & hd & y0 & st & r & X & b0 & c & y & b & HP & Mg & Ub & R1 & Yb & Cr & Far).
 destruct (lin3i31_laws.carry_law n ltac:(clear - K;lia)) as [jc Ca].
 destruct (lin3i28_link.open_to_grown n jc jc 0 j j 0 (dscG ka) _ (lin3f07_parent.endTail st) y b res _ _ c ltac:(clear - K;lia)
   Ca (lin3xy1_tower.two_wide n j j 0 K) ltac:(fold ka;(clear - K T ka;lia)) ltac:(fold ka;(clear - K T ka;lia))
   Yb Cr Fit Far) as (g & mid & Run2 & Gr & Gp).
 destruct HP as (Kn & v & -> & HW).
 destruct (lin3v17_lopen.hand_bounds n z v Kz HW) as (K5 & Cap & He1 & He2).
 pose proof (Z.lt_le_trans _ _ _ Ub Cap) as CapB.
 destruct (lin3i41_tenc.ten_closedF n j j 0 _ res b 0 g mid v r X kd hd b0 st K (Nat.le_0_l _) Cr Band CapB K5 Mg Kn Gp He1 He2 Gr)
   as (dst & Run3 & Tn).
 eexists. exists kd,v,dst.
 split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ R1 Run2) Run3)|].
 exact (conj HW Tn).
Qed.
End lin3x06_line.

Module lin3h85_turn.
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_inv lin3e41_tow lin3e41_fin lin3h36_four.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Lemma lined_e4 k w : 7<=k -> lin3e695_drop.linedUp (e4 k w).
Proof.
 intro K.
 destruct (lin3e267_law.small_residue k (k+9) 1 ltac:(lia) (lin3e41_fin.Hj9 k ltac:(lia))
   ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [q E].
 refine (lin3e695_line.from_params _ (lin3e38_lvl.PL k 3) (k+9) _ _ _ _ ltac:(lia) _ _ _
   (lin3e695_line.room_at k (k+9) 1 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) E).
 - split;[exact (lin3e38_lvl.regPL k 3 ltac:(lia))|]. split;[reflexivity|].
   exact (conj (proj2 (lin3e40_x.clsX_D lin3e39_ncfz.ucb3 (or_introl eq_refl))) (lin3e40_w4.wokG4_K k ltac:(lia))).
 - reflexivity.
 - reflexivity.
 - exact (lin3e41_fin.c4h_eq k).
Qed.
Lemma compatible_e4 k w : 3<=k -> lin3e579_class.compatible (e4 k w).
Proof.
 intro K. split;[exact (lin3e579_speed.scale_even 2)|].
 change (dc (e4 k w)) with (lin3e40_w4.c4h k). change (dh (e4 k w)) with (k+9).
 split;[rewrite (lin3e41_fin.c4h_eq k);apply Z.mod_pos_bound,lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL.
 change (dlam (e4 k w)) with (lamT 2). change (dkap (e4 k w)) with (kapT k 2).
 rewrite Z.add_comm. exact (lin3e41_fin.hres4_T k K).
Qed.
End lin3h85_turn.

Module lin3x24_calls.
Import Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3h05_origin lin3h07_free lin3h15_e504_hist lin3e20_zone lin3e34_tr
 lin3e525_tick lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Section VisitV.
Variables (n:nat) (QM:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Hypothesis K : 7<=ka.
Hypothesis Lim : forall Q, Q<=QM -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<=QM -> lin3h05_origin.roomAtO true n Q.
Theorem root_billsU (FbN:N) (T:list run) (D:nat) (post:list lev) (c:Q*tape) :
 2*D+7<=QM -> @rowReady true ka D (rfd (D-2)) ->
 freeAtT n FbN T (S (2*D+3)) (paidRoot D::post) c ->
 exists (dst:Q*tape), c -[tm]->* dst /\ freeAtT n FbN T (2*(D+2)+3) (rowAt ka (D+2) post) dst /\
  @rowReady true ka (D+2) (rfd D).
Proof.
 intros HW Y Fr.
 destruct (lin3x03_calls.run_quiet n ltac:(clear - K;lia) D 3 FbN T post c ltac:(lia)
   (fun J L=>Lim J ltac:(clear - L HW;lia)) (fun J L=>Room J ltac:(clear - L HW;lia)) Y Fr)
   as (dst & Run & Far & O & F & _).
 assert (E:@lin3x03_quiet.quietRow true ka (2*(D+2)) (startRow (D+2) (rfd D)) 3 =
   @lin3h16_e512_turn.lastRow true ka (D+2) (rfd D)).
 { unfold lin3h16_e512_turn.lastRow.
   replace (2*(D+2)+2) with (S (S (2*(D+2)))) by (clear;lia).
   replace (2*(D+2)+1) with (S (2*(D+2))) by (clear;lia). reflexivity. }
 rewrite E in Far,O,F.
 exists dst. split;[exact Run|]. split;[unfold rowAt;replace (D+2-2) with D by (clear;lia);exact Far|].
 split;[exact (@lin3h18_call.refund_rich true ka D ltac:(lia) (Lim (2*D+3) ltac:(lia)))|exact (conj O F)].
Qed.
Theorem call_walkingV (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3e674_clock.walkingVisits (Pnx up) (lin3i36_line.callG n) M (lin3i36_line.callV n FbN).
Proof.
 intros HM R j t c v Tail Hj [Far Y] Wk.
 destruct (lin3x03_calls.root_carryU n ltac:(clear - K;lia) FbN R Tail R (2*j+4) t t v ((lin3i36_line.callG n) j) c
   (Room (2*(2*j+4)+3) ltac:(clear - HM Hj;lia)) (Lim (2*(2*j+4)+3) ltac:(clear - HM Hj;lia))
   Y eq_refl eq_refl Wk Far) as (mid & Run & Fr).
 destruct (root_billsU FbN Tail (2*j+4) v mid ltac:(clear - HM Hj;lia) Y Fr)
   as (dst & Run2 & Far2 & Y2).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|].
 unfold lin3i36_line.callV. replace (2*S j+4) with (2*j+4+2) by (clear;lia).
 replace (2*j+4+2-2) with (2*j+4) by (clear;lia). exact (conj Far2 Y2).
Qed.
Theorem call_visitsV (FbN:N) (M:nat) : 4*M+11<=QM ->
 lin3i36_visit.visitsV (Pnx up) (lin3i36_line.callG n) M (lin3i36_line.callV n FbN).
Proof. intro HM. exact (conj (lin3i36_line.call_flexible n FbN) (call_walkingV FbN M HM)). Qed.
End VisitV.
End lin3x24_calls.

Module lin3xg2_orbit.
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_inv lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3h22_values.
Local Open Scope nat_scope.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rapid := lin3e318_three.rapid.
Local Notation dscG := lin3i31_tower.dscG.
Local Opaque lin3h22_values.amountAt.
Lemma compatible_d3 ka a b w : 3<=ka -> compatible (lin3e41_fin.d3K ka a b w).
Proof.
 intro K. set (d2:=lin3e41_fin.d3K ka a b w).
 split;[exact (lin3e579_speed.scale_even 1)|].
 split;[change (dc d2) with (lin3e40_l3.c3h ka);change (dh d2) with (ka+7);unfold lin3e40_l3.c3h,lin3e39_inst.c3K;apply Z.mod_pos_bound;apply lin3e9_inv.mZ_pos|].
 unfold lin3e573_order.capital,lin3e27_geo.vL. change (dlam d2) with (lamT 1). change (dkap d2) with (kapT ka 1).
 change (dc d2) with (lin3e40_l3.c3h ka). change (dh d2) with (ka+7).
 rewrite Z.add_comm. exact (lin3e41_fin.hres3_T ka K).
Qed.
Section Orbit.
Variables (n M:nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
(* Facts about the rows that the orbit reads. *)

Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma row_profile k z : dscG k (S z)=profile k z.
Proof.
 destruct z as [|z];[|reflexivity]. rewrite lin3e584_row.profile_zero. reflexivity.
Qed.
Lemma facts_row j : j<=M -> dlam (ds j)=lamT (S (S j)) /\ rapid (ds j) /\ linedUp (ds j) /\ compatible (ds j) /\ dh (ds j)<=4*ka+20.
Proof.
 intro H. assert (K3:3<=ka) by (clear - K;lia). pose proof k7 as K7.
 split;[exact (proj1 (lin3xg2_rows.coords n j))|].
 destruct j as [|z].
 - split;[exact (lin3h78_wide.rapid_e4 ka 0 K3)|].
   split;[exact (lin3h85_turn.lined_e4 ka 0 K7)|].
   split;[exact (lin3h85_turn.compatible_e4 ka 0 K3)|]. change (dh (ds 0)) with (ka+9). clear - K. lia.
 - rewrite (row_profile ka z). assert (Zk:z<=ka) by (clear - H EM;lia).
   destruct (lin3e658_general.broad_profile ka z ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K7))) Zk) as (Ra & _).
   split;[exact Ra|]. split;[exact (lin3e695_line.profiles_lined ka z ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K7))) Zk)|].
   split;[exact (proj2 (proj2 (lin3e648_wide.profiles ka z ((lin3r_rules.le_4_6 _ (PeanoNat.Nat.lt_le_incl _ _ K7))) Zk)))|].
   change (dh (profile ka z)) with (lin3e270_range.span ka (lin3e584_row.rowIndex z)).
   unfold lin3e270_range.span,lin3e584_row.rowIndex. clear - K Zk. lia.
Qed.
Lemma size j : j<=195+ka -> Pnx (dP (ds j))=dP (ds (S j)).
Proof. intro H. exact (eq_sym (proj1 (lin3i34_ten.dsc_chain ka j K H))). Qed.
Lemma link j i : j<=195+ka -> childClock (ds j) (bT j) i=rowIn (ds (S j)) (bT (S j)) i.
Proof. intro H. symmetry. exact (lin3ex6u_c_h50_bridge.clock_link (ds j) (ds (S j)) (bT j) i (lin3i34_ten.dsc_chain ka j K H)). Qed.
Lemma chain_two : lin3e41_tow.ChD d2 (ds 0).
Proof. exact (lin3e41_fin.ch34_K ka 80 80 0 (ka+9) (S (ka+9)) 0 ltac:(clear - K;lia)). Qed.
Lemma link_two i : childClock d2 amK i=rowIn (ds 0) (bT 0) i.
Proof. symmetry. exact (lin3ex6u_c_h50_bridge.clock_link d2 (ds 0) amK i chain_two). Qed.
Lemma compatible_two : compatible d2. Proof. exact (compatible_d3 ka 80 80 0 ltac:(clear - K;lia)). Qed.
Lemma below_two : Pnx (upperP ka)=dP d2.
Proof. exact (eq_sym (lin3h87_two.e2_next ka)). Qed.
Lemma two_size : dh d2<=4*ka+20. Proof. change (dh d2) with (ka+7). clear - K. lia. Qed.
Lemma two_rapid : rapid d2. Proof. exact (lin3e318_three.middle_rapid ka 80 80 0 ltac:(clear - K;lia)). Qed.
End Orbit.
End lin3xg2_orbit.

Module lin3yb1_rect.
(* The number lX k i u a of lin3yb1_date is the row's own valueAt, for any deck with the size of row i. *)
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation massR := lin3w11_mass.massR.
Local Opaque kapT lamT.
Theorem scaled_value k i d r u a W : LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> vL (lamT (S i)) (kapT k (S i)) r=W -> 16336*W=massR k i -> (a<=u)%nat -> 16336*vL (lamT (S i)) (kapT k (S i)) (valueAt d r u a)=lin3yb1_date.lG k i u a.
Proof.
 intros D El Ek B Ma A. pose proof (lin3i43_cut.mass_at d r u a D A) as V. rewrite El,Ek,B in V.
 rewrite V. unfold lin3yb1_date.lG. rewrite <-Ma. ring.
Qed.
(* The number lX is the row's value *)
Theorem value_is k i d r u a W : LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> vL (lamT (S i)) (kapT k (S i)) r=W -> 16336*W=massR k i -> (a<=u)%nat -> valueAt d r u a=lin3yb1_date.lX k i u a.
Proof.
 intros D El Ek B Ma A. pose proof (scaled_value k i d r u a W D El Ek B Ma A) as V.
 pose proof (lin3w11_mass.lam_big (S i)) as L. change (2^20) with 1048576 in L.
 unfold lin3yb1_date.lX. rewrite <-V,Z.mul_comm,Z.div_mul by discriminate. unfold vL.
 replace ((lamT (S i)-1)*valueAt d r u a+kapT k (S i)-kapT k (S i)) with (valueAt d r u a*(lamT (S i)-1)) by ring. rewrite Z.div_mul by lia. reflexivity.
Qed.
End lin3yb1_rect.

Module lin3yb1_zero.
(* Marker 0 of every row of the line is saved at its last visit, with nothing assumed beyond the dates. The identity between two neighbouring rows (the next row's marker 0 is four times the value) is homogeneous in the masses, so it holds for the line's masses massR / 16336 as well.
   row_link and next_quarter : row i's price under the ceiling at every date before u -> the next row's marker 0 at thirdLength u - 1 is at most 2 tops, hence at most AP.
   cap_root: the root limit at date 4m+11 -> the same for row two at m. *)
Import lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e549_second
 lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows lin3exv_edge.
Local Open Scope Z_scope.
Local Notation lG := lin3yb1_date.lG.
Local Opaque lamT kapT kap2K.
Theorem mass_row k j t : (3<=t)%nat -> mm (lamT (S j))^3*lG k (S j) (t-3) 0=Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))*lG k j (4*t) (2*t).
Proof.
 intro T. unfold lin3yb1_date.lG. pose proof (lamT_ge (S j)) as L. rewrite gain_base,gain_even by lia. cbn [massR]. rewrite child_form,(lam_S (S j)).
 rewrite <-(power_split (mm (lamT (S j))) t T). ring.
Qed.
Theorem mass_root k t : (3<=t)%nat -> mm (lamT 0)^3*lG k 0 (t-3) 0=Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))*(gainAt (lamT 0) (4*t-1) (2*t)*startMass k).
Proof.
 intro T. unfold lin3yb1_date.lG. rewrite gain_base,(lam_S 0). pose proof (base_child k) as B. pose proof (gain_root (lamT 0) t ltac:(lia)) as G. rewrite <-(power_split (mm (lamT 0)) t T) in G.
 change (massR k 0) with (basePrice k). change (PL k 1) with (upperP k). refine (root_alg (lamT 0) _ _ _ _ _ _ _ _ B G). pose proof (lamT_ge 0) as L. intro Z0. rewrite Z0 in L. apply L. reflexivity.
Qed.
Lemma tops_ap k j : (4<=k)%nat -> 2*4^Z.of_nat (PL k (S (S j)))<=AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j ltac:(lia))). lia. Qed.
Lemma row_link k j t x x' : (7<=k)%nat -> (3<=t)%nat -> 16336*vL (lamT (S j)) (kapT k (S j)) x=lG k j (4*t) (2*t) -> 16336*vL (lamT (S (S j))) (kapT k (S (S j))) x'=lG k (S j) (t-3) 0 ->
 linked k (S j) x x'.
Proof.
 intros K T E E'. pose proof (mass_row k j t T) as Ma. rewrite <-E,<-E' in Ma.
 split.
   - assert (N:0<=lG k j (4*t) (2*t)) by (unfold lin3yb1_date.lG;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (massR_pos k j ltac:(lia)))]). rewrite <-E in N. unfold vL in N. lia.
   - unfold vL in Ma. revert Ma. generalize (mm (lamT (S j))^3) (Sp (lamT (S j))*Gr (lamT (S j)) (4^Z.of_nat (PL k (S (S j))))) ((lamT (S (S j))-1)*x'+kapT k (S (S j))) ((lamT (S j)-1)*x+kapT k (S j)). clear. intros a b c d H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring.
Qed.
(* The root's last call. *)
Lemma root_link k m x' : (4<=k)%nat -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 m 0 ->
 let u:=(4*m+11)%nat in
 let x:=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) u (lin3e259_index.markerAt 2 u) in
 linked k 0 x x' /\ vL (lamT 0) (kapT k 0) x=increase u*lin3h68_root.startMassL true k.
Proof.
 intros K E'. unfold increase. cbv zeta. set (t:=(m+3)%nat).
 assert (Mk:lin3e259_index.markerAt 2 (4*m+11)=(2*t)%nat) by (unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;symmetry;apply (Nat.div_unique (4*m+11+1) 2 (2*t) 0);unfold t;lia).
 rewrite Mk. replace (4*m+11)%nat with (4*t-1)%nat by (unfold t;clear - t;lia).
 set (d:=lowD k 3). set (r:=@lin3h15_e504_hist.due true k 0%nat). set (x:=valueAt d r (4*t-1) (2*t)).
 pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k ltac:(lia)))) as D.
 pose proof (mass_mark d r (4*t-1) (2*t) D ltac:(unfold t;lia)) as V. fold x in V.
 unfold d in V. rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in V.
 assert (V1:vL (lamT 0) (kapT k 0) x=gainAt (lamT 0) (4*t-1) (2*t)*lin3h68_root.startMassL true k).
 { change (lamT 0) with lam2. change (kapT k 0) with (kap2K k). unfold lin3h68_root.startMassL. rewrite !lin3w13_rootg.cap_form. exact V. }
 clear V.
 pose proof (mass_root k t ltac:(unfold t;lia)) as Ma. replace (t-3)%nat with m in Ma by (unfold t;lia). rewrite <-E' in Ma.
 rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)) in Ma.
 split;[|exact V1]. split.
   - assert (N:0<=vL (lamT 0) (kapT k 0) x) by (rewrite V1;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive true k ltac:(lia)))]). unfold vL in N. exact N.
   - change (Z.sub (lamT 0) 1*x+kapT k 0) with (vL (lamT 0) (kapT k 0) x). change ((lamT 1-1)*x'+kapT k 1) with (vL (lamT 1) (kapT k 1) x'). rewrite V1.
     revert Ma. generalize (mm (lamT 0)^3) (Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))) (vL (lamT 1) (kapT k 1) x') (gainAt (lamT 0) (4*t-1) (2*t)) (lin3h68_root.startMassL true k). clear. intros a b c g s H.
     apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring.
Qed.
Theorem cap_root k m x' : (5<=k)%nat -> @lin3h17_e546_gate.rootLimit true k (4*m+11) -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 m 0 -> x'<=AP (PL k 2).
Proof.
 intros K Lim E'. destruct (root_link k m x' ltac:(lia) E') as (Lk & V1).
 set (x:=valueAt (lowD k 3) (@lin3h15_e504_hist.due true k 0%nat) (4*m+11) (lin3e259_index.markerAt 2 (4*m+11))) in *.
 assert (H:4*x<=4^Z.of_nat (PL k 1)).
 { assert (F1:vL (lamT 0) (kapT k 0) x<=limitMass k) by (rewrite V1;exact (proj1 (lin3h68_root.full_limitL true k (4*m+11)) Lim)).
   rewrite lin3w13_rootg.limit_form,lin3w13_rootg.m2_form in F1. change (vL (lamT 0) (kapT k 0) x) with (vL lam2 (kap2K k) x) in F1. rewrite lin3w13_rootg.cap_form in F1. change (PL k 1) with (upperP k).
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)) as D4.
   revert F1 D4. generalize x ((4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16))/4) (4^Z.of_nat (upperP k)). clear. intros. lia. }
 exact (Z.le_trans _ _ _ (next_quarter k 0 x x' K Lk H) (tops_ap k 0 ltac:(clear - K;lia))).
Qed.
End lin3yb1_zero.

Module lin3yb1_kind.
(* The kind of a row of the line from its date. k = level n, m = the root's last call, U = lin3yb1_date.lU k m (dates), D = lM k m (deadlines), table
   index i: 0 = row two, S j = row j+3.
   A row can carry only in slot 3 and with price at most AP. *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3h22_values.amountAt.
Definition row_carry (k m i:nat) : Prop := lU k m i<lM k m i /\ (lP k i (lU k m i)<=AP (lSz k i))%Z /\ sl (lU k m i)=3.

(* marker 0 of the next row, from any two decks with the line's masses *)
Theorem zero_dk k i d r W d' r' W' t : 7<=k -> LvD d -> dlam d=lamT (S i) -> dkap d=kapT k (S i) -> lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) r=W -> (16336*W=lin3w11_mass.massR k i)%Z ->
 LvD d' -> dlam d'=lamT (S (S i)) -> dkap d'=kapT k (S (S i)) -> lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) r'=W' -> (16336*W'=lin3w11_mass.massR k (S i))%Z ->
 3<=t -> lin3yb1_date.lOk k i (4*t)=true -> (valueAt d' r' (t-3) 0<=AP (PL k (S (S (S i)))))%Z.
Proof.
 intros K D El Ek B Ma D' El' Ek' B' Ma' T Ok. set (x:=valueAt d r (4*t) (2*t)). set (x':=valueAt d' r' (t-3) 0).
 pose proof (lin3yb1_rect.scaled_value k i d r (4*t) (2*t) W D El Ek B Ma ltac:(lia)) as E.
 pose proof (lin3yb1_rect.scaled_value k (S i) d' r' (t-3) 0 W' D' El' Ek' B' Ma' ltac:(lia)) as E'.
 refine (Z.le_trans _ _ _ (lin3exv_edge.next_quarter k (S i) x x' ltac:(lia) (lin3yb1_zero.row_link k i t x x' K T E E') _) (lin3yb1_zero.tops_ap k (S i) ltac:(lia))).
 unfold lin3yb1_date.lOk,lin3yb1_date.lP,lin3yb1_date.lCeil,lin3yb1_date.lSz in Ok. apply Z.leb_le in Ok.
 replace ((4*t)/2) with (2*t) in Ok by (apply (Nat.div_unique (4*t) 2 (2*t) 0);lia).
 rewrite <-(lin3yb1_rect.value_is k i d r (4*t) (2*t) W D El Ek B Ma ltac:(lia)) in Ok. fold x in Ok.
 pose proof (Z.mul_div_le (4^Z.of_nat (PL k (S (S i)))-(12*Z.of_nat (PL k (S (S i)))+16)) 4 ltac:(lia)). lia.
Qed.
Section Kind.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.lU ka m (ka-5)=49.
Hypothesis NT : U 0<m.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Lemma EM : ka=M+6. Proof. clear - K. lia. Qed.
Lemma low i : i+5<=ka -> 49<=U i. Proof. exact (lin3yb1_date.low49 ka m K9 Tp i). Qed.
Lemma date_of i : i+5<=ka -> U i=thirdDate (thirdLength (U i))+sl (U i) /\ sl (U i)<=3.
Proof. intro I. apply lin3yb1_date.split_date. pose proof (low i I). lia. Qed.
Lemma two_dt : dt2 h2x q2=U 0. Proof. exact (lin3yb1_date.two_date ka m K9 Tp). Qed.
Lemma row_dt j : j<=M -> dt Hf qf j=U (S j). Proof. exact (lin3yb1_date.row_date ka m K9 Tp j). Qed.
Lemma row_mj j : Mj j=D (S j). Proof. exact (lin3yb1_date.row_dead ka m j). Qed.
Lemma Ch : lin3xg2_rows.rowChainG M m h2x q2 Hf qf.
Proof.
 split;[rewrite two_dt;exact NT|]. intros j J. rewrite (row_dt j J),row_mj. exact (lin3yb1_date.date_dead ka m (S j)).
Qed.
Lemma base2 : lin3e27_geo.vL (lamT 1) (kapT ka 1) amK=lin3h68_price.basePriceL true ka.
Proof. pose proof (lin3xg2_rows.base_two n m K Lim) as B. rewrite lin3e41_fin.lam3_T,(lin3e41_fin.kap3K_T ka) in B. exact B. Qed.

End Kind.
End lin3yb1_kind.

Module lin3yb7_ready.
(* The same date estimate gives both the age of a line row and the
   room needed to read its fee. *)
Local Open Scope nat_scope.
Definition dateOK := lin3xw7_clock.dateOK.
Theorem date_top k m i : 7<=k -> i+5<=k -> 49<=lin3yb1_date.lU k m (k-5) -> dateOK k (S i) (lin3yb1_date.lU k m i).
Proof. intros _ I T. exact (lin3xw7_clock.at_row k i _ (lin3yb1_date.low_top k m T i I)). Qed.
End lin3yb7_ready.

Module lin3xy1_near.
(* A marker gains at least one bit, while a missing visit costs at most
   149 bits. Allow another 14 bits for the line's division by 16336.
   This leaves two spare visits at level 7 and five at all later levels. *)
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dM := lin3e41_tow.dM.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation lamT := lin3e39_inst.lamT.
Lemma gain_back l M d : 2<=l<2^149 -> (d+2*(14+149*d)<=M)%nat -> 16336*gainAt l M 0<=gainAt l (M-d) ((M-d)/2).
Proof.
 intros (L & Lu) HM. set (j:=((M-d)/2)%nat). assert (J:(14+149*d<=j)%nat) by (unfold j;apply Nat.div_le_lower_bound;(clear - HM;lia)).
 assert (J2:(j<=M-d)%nat) by (unfold j;apply Nat.Div0.div_le_upper_bound;lia).
 unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (Z.of_nat d+Z.of_nat j+Z.of_nat (M-d-j)) by lia. rewrite !Z.pow_add_r by (clear - HM J j;lia).
 rewrite !Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 assert (A:16336*l^Z.of_nat d<=2^Z.of_nat j).
 { refine (Z.le_trans _ (2^14*(2^149)^Z.of_nat d) _ _ _).
   - apply Z.mul_le_mono_nonneg;[lia|lia|apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l;lia].
   - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia. }
 apply (Z.le_trans _ (2^Z.of_nat j*l^Z.of_nat j));[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|exact A]|].
 rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. clear - HM L;lia.
Qed.
Lemma lam_one : 2<=lamT 1<2^149.
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.

Theorem spare k d : (7<=k)%nat -> (d+2*(14+149*d)<=lin3xw3_top.Lk (k-5))%nat ->
 (rU k 0+d<=rM k 0)%nat /\ lin3yb1_date.lOk k 0 (rM k 0-d)=false.
Proof.
 intros K Room. pose proof (proj1 (lin3xw3_low.natlow k ltac:(lia))) as Dl.
 set (M:=rM k 0) in *. assert (HM:(d+2*(14+149*d)<=M)%nat) by exact (Nat.le_trans _ _ _ Room Dl).
 destruct (lin3yb1_date.lOk k 0 (M-d)) eqn:E.
 2:{ split;[|reflexivity]. pose proof (lin3xy9_top.row_most k 0 _ K ltac:(lia) E). lia. }
 apply lin3yb1_date.ok_mass in E. unfold lin3yb1_date.lG in E.
 pose proof (lin3w11_mass.massR_pos k 0 ltac:(lia)) as W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ W) (gain_back _ _ _ lam_one HM)) as H.
 rewrite <-Z.mul_assoc in H.
 pose proof (proj2 (Z.mul_lt_mono_pos_l 16336 _ _ ltac:(lia)) (Z.le_lt_trans _ _ _ H E)) as A.
 rewrite <-(lin3exv_rows.row_mass_at k 0 _ _ M 0 (lin3xu0_row.row_is k 0 ltac:(lia) ltac:(lia)) ltac:(lia)) in A.
 assert (B:valueAt (rD k 0) (rR k 0) M 0<=dM (rD k 0)).
 { rewrite lin3xu0_row.row_ceiling,lin3xu0_row.row_size by lia.
   unfold lin3e304_many.threshold,lin3e27_geo.vL in A. cbv zeta in A. unfold lin3e586_gain.ceiling.
   pose proof (proj1 lam_one). apply Z.lt_succ_r.
   apply (proj2 (Z.mul_lt_mono_pos_l (lamT 1-1) _ _ ltac:(lia))). unfold Z.succ. lia. }
 exact (False_rect _ (Nat.lt_irrefl M (lin3xw9_root.before_deadline k M ltac:(lia) B))).
Qed.
Theorem five_back k : (8<=k)%nat -> (rU k 0+5<=rM k 0)%nat /\
 lin3yb1_date.lOk k 0 (rM k 0-5)=false.
Proof.
 intro K. apply spare;[lia|]. pose proof (lin3xw3_top.Lk_three (k-5) ltac:(lia)). lia.
Qed.
End lin3xy1_near.

Module lin3xy2_mid.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin lin3e226_space lin3h22_values
 lin3v20_mid lin3r_rules lin3b2_rle.
Local Open Scope nat_scope.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation rowP := lin3i25_sizes.rowP.
Local Opaque lin3h22_values.amountAt.
Definition endsCallM n m l h W (B:list run->list run) : Prop :=
 forall FbN R z t c,lin3i36_line.callV n FbN R h z c -> lin3h53_stack.stackOver l z t ->
 exists dst,c -[tm]->+ dst /\ lin3w09_root.callEnd n m FbN (B (runsZ W t R)) dst.
(* At the tenth visit the rows retain the dates reached on the way in. *)
Definition midOrbitM n m j (B:list run->list run) : Prop :=
 let ka:=level n in let M:=ka-6 in let d2:=lin3e41_fin.d3K ka j j 0 in
 let amK:=@lin3h22_values.amountAt true ka 0 in let h:=13*4^(S M)-3 in
 let l:=lin3h53_stack.moved (lin3i27_grow.rowsUp n d2 (dscG ka) 0 (S M)) 10 in
 endsCallM n m ((d2,amK,h)::l) (lin3e565_seed.thirdDate h) (dP (dscG ka (S M))) B.
Definition lineMidM n m j (B:list run->list run) : Prop :=
 let ka:=level n in let z:=ka-7 in let T:=dP (profile ka (S z)) in let Cc:=Pnx T in
 let e:=exitSize n in let C:=Pnx (lin3e223_place.upperP ka) in let f:=lin3i25_sizes.farX e C (ka-4) in let M:=ka-6 in
 forall (FbN:N) kd v (c:Q*tape),
  lin3i41_tenf.irrTenF n (lin3e41_fin.d3K ka j j 0) (dscG ka) FbN (S M) kd (2+v+f) c ->
  exists zn (R:list run) (c1:Q*tape) s p,
   c -[tm]->+ c1 /\
   lin3w09_root.callEnd n m FbN (B (runsZ T zn R)) c1 /\
   lin3i13_top.holdAt T zn /\
   lin3e626_kind.suffix s p=den R 0inf /\ (forall one,s<>lin3e626_kind.Swept one) /\
   Cc+(2+v+f)<=p<=Cc+(2+v+f)+2.
Theorem line_midM n m j (B:list run->list run) :
 9<=level n -> midOrbitM n m j B -> lineMidM n m j B.
Proof.
 intros K Ends.
 unfold lineMidM.
 intros FbN kd v c Ten.
 set (C:=Pnx (lin3e223_place.upperP (level n))) in *. set (M:=level n-6) in *.
 set (T:=dP (profile (level n) (S (level n-7)))) in *. set (Cc:=Pnx T) in *.
 set (d2:=lin3e41_fin.d3K (level n) j j 0) in *.
 set (ff:=dscG (level n) (S (level n-6))) in *.
 destruct Ten as (sk & pk & tt & rho & z & y0 & w & KC & (R & Suf & Free) & O & St & Hold & Rd).
 destruct (Ends FbN R z w c) as (c1 & Run & Ref).
 { unfold lin3i36_line.callV. fold M. revert Free Rd. generalize (lin3e565_seed.thirdDate (13*4^(S M)-3)).
   intros u Free Rd. replace (2*u+4) with (2*S u+2) by (clear;lia). exact (conj Free Rd). }
 { exists y0. exact (conj O St). }
 change (dscG (level n) (S M)) with ff in Ref.
 change (lin3i13_top.holdAt (dP ff) w) in Hold.
 assert (ET:dP ff=T) by exact (top_scale (level n) ltac:(clear - K;lia)).
 assert (ES:dP ff=rowP C (S (S M))) by exact (lin3i34_ten.dsc_size (level n) (S (level n-6))).
 assert (EC:rowP C (S (S (S M)))=Pnx (dP ff)) by (rewrite ES;reflexivity).
 fold C M in Suf. rewrite EC in Suf.
 destruct (far_window kd sk pk tt _ (Pnx (dP ff)) rho KC) as (NS' & Pw).
 unfold Cc. rewrite <-ET.
 eexists w,R,c1,_,_. split;[exact Run|]. split;[exact Ref|].
 split;[exact Hold|]. split;[exact Suf|]. exact (conj NS' Pw).
Qed.
End lin3xy2_mid.

Module lin3xy2_sweep.
(* The line step over the orbit with a map (lin3xy2_mid). The sweep is a hypothesis (sweepM). *)
(* What a sweep has to give, for a map B and z+3 rows in all. *)
Import lin3e41_tow lin3e221_loop lin3r_rules lin3e20_zone lin3e223_place lin3e93_sweep lin3b2_rle lin3xy2_mid.
Local Open Scope nat_scope.
Local Opaque upperP.
Definition sweepM (n m z:nat) (B:list run->list run) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in
 forall (FbN:N) zn (R:list run) (c:Q*tape),
 lin3w09_root.callEnd n m FbN (B (runsZ T zn R)) c ->
 exists (dst:Q*tape) q' fl,c -[tm]->* dst /\ 2*T<=q'<=16*T /\ lin3i44_tape.atGM (lin3e395_band.initial_width (S n) FbN) (S n) (10+Z.of_nat (3+z)) (lin3f27_fold.liftP (3+z) (Pnx (upperP (level n))))
  (fl,3) q' (runsZ T zn R) dst.
Theorem line_step_sweepM n m z j res (B:list run->list run) (dst0:Q*tape) :
 let ka:=level n in
 ka=z+7 ->
 Nat.even n=false -> 9<=ka ->
 lin3i25_band.irrBand n res ->
 midOrbitM n m j B ->
 sweepM n m z B ->
 lin3f85_top.endStateM n (lin3v17_lopen.handFacts n z) res dst0 ->
 exists dst,dst0 -[tm]->+ dst /\ lin3v11_rear.rear (S n) (S (S z)) dst.
Proof.
 intros ka K Odd K9 Band Orb SW End.
 set (T:=dP (profile ka (S z))) in *. set (Cc:=Pnx T) in *.
 assert (N4:4<=n) by (clear - K9;unfold ka,level in K9;lia).
 pose proof (line_midM n m j B ltac:(clear - K9;unfold ka in K9;lia) Orb) as Mid.
 destruct (lin3x06_line.line_open_ten26 n j z res dst0 Odd K9 Band K End)
   as (FbN & kd & v & c & Run1 & HW & Tn).
 destruct (Mid FbN kd v c Tn)
   as (zn & R & c1 & s & p & Run2 & Ref & Hold & Sf & NS & Pw).
 fold ka in Ref,Hold,Pw. replace (ka-7) with z in Ref,Hold,Pw by (clear - K;lia).
 fold T in Ref,Hold,Pw.
 destruct (SW FbN zn R c1 Ref) as (mid & q' & fl & Run3 & Win & At).
 fold ka T in Win,At.
 pose proof (lin3v17_line.lift_top ka z (3+z) K eq_refl) as ET. fold T in ET.
 rewrite ET in At.
 set (rr:=(10+Z.of_nat (3+z))%Z) in *.
 assert (Rr:(1<=rr<Z.of_nat T)%Z).
 { destruct (lin3v05_band.top_facts ka z K) as (_ & HT & _ & _ & Hz & _).
   cbv zeta in HT,Hz. fold T in HT. unfold rr. clear - HT Hz. lia. }
 destruct (lin3zh8_top.rear_word rr _ n T zn R q' 3 fl mid Rr Hold (or_intror eq_refl) Win At)
   as (mid2 & bb & q1 & Q1 & Q2 & Run4 & Rear).
 pose proof (lin3v17_lsize.line_range n z v p K HW Pw) as Tail.
 pose proof (lin3v05_end.end_facts n (S z) q1 p ltac:(fold ka;lia) ltac:(fold ka T;lia) Tail) as Bounds.
 assert (He:Nat.even (S n)=true) by (rewrite Nat.even_succ,<-Nat.negb_even,Odd;reflexivity).
 pose proof (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run2 Run3) Run4) as RunA.
 exists mid2. split;[exact (progress_trans _ _ _ _ Run1 RunA)|].
 exists (rr+3)%Z,s,p,R. exists (PEof Cc),(q1+5+3*T+9+Cc+3),bb. exists (lin3e395_band.initial_width (S n) FbN).
 split;[unfold rr;clear;lia|]. split;[change (level (S n)) with (S ka);lia|].
 split;[exact Sf|]. split;[exact NS|]. split;[exact Bounds|].
 exact (conj (lin3i18_cap.width_cap_level (S n) FbN (S (S z)) He) Rear).
Qed.
End lin3xy2_sweep.

Module lin3xy9_far.
(* The line clears the ceiling five visits before the ordinary
   deadline. Its own deadline is at least as late. *)
Local Open Scope Z_scope.
Local Notation PL := lin3e38_lvl.PL.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation rootM := lin3yb1_own.rootM.
Theorem two_far k : (9<=k)%nat -> (lU k (rootM k) 0+5<=lM k (rootM k) 0)%nat.
Proof.
 intro K. destruct (lin3xy1_near.five_back k ltac:(lia)) as (M & Over).
 pose proof (lin3yb1_date.date_most k (rootM k) 0 _ Over).
 change (lM k (rootM k) 0) with (S (rootM k)).
 pose proof (lin3xy9_top.dead_order k ltac:(lia)). lia.
Qed.
Lemma ap_toll k i : (7<=k)%nat -> AP (lSz k i)<tollL (lSz k i).
Proof.
 intro K. pose proof (lin3e38_lvl.regPL k (S (S i)) ltac:(lia)) as Rs. change (lSz k i) with (PL k (S (S i))).
 pose proof (lin3h78_wide.toll_form _ Rs) as Tf. pose proof (lin3h78_wide.ap_form _ Rs) as Af. lia.
Qed.
End lin3xy9_far.

Module lin3xz2_num.
(* A visit above the ceiling at a date 0 mod 4 forces the next row past its toll.
   above handles all price scales. rise applies it to the deck and
   lin3xz5_up.tie_pays applies it to the line. *)
(* Homogeneity lets us apply the exact law to integral values Sp l * G
   and G', with both offsets zero, since Sp l * (l-1) = m*m-1. *)
Local Open Scope Z_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation mm := lin3exv_law.mm.
Local Notation Sp := lin3exv_law.Sp.
Local Notation Gr := lin3exv_law.Gr.
Local Notation lG := lin3yb1_date.lG.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation tollL := lin3e227_upper.tollL.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma mass_step k n b G G' : (6<=k)%nat -> 0<=b ->
 let l:=lamT n in let X:=4^Z.of_nat (PL k (S n)) in
 b*((l-1)*X)<=8*G -> mm l^3*G'=Sp l*Gr l X*G ->
 b*lin3e27_geo.vL (lamT (S n)) (kapT k (S n)) (22000*X^4)<=G'.
Proof.
 intros K B l X H E. pose proof (lin3w11_mass.lam_big n) as L. fold l in L.
 assert (Xm:mm l<=X).
 { refine (Z.le_trans _ _ _ (lin3exv_rows.mm_small k n ltac:(clear - K;lia)) _). unfold X. apply Z.pow_le_mono_r;[lia|].
   change (PL k (S n)) with (lin3e20_zone.Pnx (PL k n)). unfold lin3e20_zone.Pnx. lia. }
 pose proof (lin3exv_law.sp_unit l) as Su. pose proof (lin3exv_law.sp0 l L) as S0. pose proof (lin3exv_law.n0 l L) as N0.
 pose proof (lin3e40_w4.lamT_ge n) as L2. fold l in L2. pose proof (lin3exv_law.m2 l L) as M2.
 assert (GX:0<=G) by (cut (0<=b*((l-1)*X));[lia|apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]]).
 assert (F:(mm l-2)*(262144*X^3)*(Sp l*G)<=mm l*G').
 { replace G' with (G'+0) by lia. refine (lin3exv_law.four_least l X 0 _ 0 _ 0 0 L Xm ltac:(lia) ltac:(lia) _ _).
   - rewrite Z.add_0_r,Z.mul_assoc,(Z.mul_comm (l-1)),Su. apply Z.mul_nonneg_nonneg;lia.
   - rewrite !Z.add_0_r. rewrite <-Su at 1. rewrite (Z.mul_comm (Sp l*(l-1))),Z.mul_assoc,E. ring. }
 pose proof (proj1 (lin3exv_law.mm_big _ L)) as Mb. pose proof (proj2 (lin3exv_rows.kap_small k (S n) ltac:(clear - K;lia))) as Kp.
 unfold lin3e27_geo.vL. rewrite (lin3exv_rows.lam_S n) in Kp|-*. fold l X in Kp|-*.
 revert H F Su S0 N0 Mb Kp Xm. generalize (kapT k (S n)) (Sp l) (mm l). clearbody X l. clear K L L2 E.
 intros kp s m H F Su S0 N0 Mb Kp Xm. change (2^41) with 2199023255552 in Mb.
 apply (proj2 (Z.mul_le_mono_pos_l _ _ m ltac:(lia))). refine (Z.le_trans _ _ _ _ F).
 pose proof (Z.mul_le_mono_nonneg_l _ _ ((m-2)*(262144*X^3)*s) ltac:(repeat apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia) H) as A.
 replace ((m-2)*(262144*X^3)*s*(b*((l-1)*X))) with (b*(s*(l-1))*((m-2)*(262144*X^4))) in A by ring. rewrite Su in A.
 assert (Q:8*(m*(22000*X^4+65*X))<=(m-2)*(262144*X^4)).
 { replace (X^4) with (X*(X*(X*X))) by ring. nia. }
 pose proof (Z.mul_le_mono_nonneg_l _ _ (b*(m*m-1)) ltac:(apply Z.mul_nonneg_nonneg;lia) Q).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (b*m) ltac:(apply Z.mul_nonneg_nonneg;lia) Kp). lia.
Qed.
Lemma gain_marks l M : 3<=l -> (4<=M)%nat -> 81*gainAt l M 0<=gainAt l M 4.
Proof.
 intros L HM. unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (4+Z.of_nat (M-4)) by lia. rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 change (Z.of_nat 4) with 4. replace (81*l^4) with ((3*l)^4) by ring. apply Z.pow_le_mono_l. lia.
Qed.
(* A uniform lower bound for both normalizations of the price.
   b = 1 for a row of the deck, b = 16336 for a row of the line.
   Keep the factor b throughout, including the kappa term. *)
Theorem above k i u b : (6<=k)%nat -> (49<=u)%nat -> (u mod 4=0)%nat -> 0<=b ->
 let X:=4^Z.of_nat (lSz k i) in let D:=thirdLength u in
 b*((lamT (S i)-1)*X)<=8*lG k i u (u/2) ->
 let V:=lin3e27_geo.vL (lamT (S (S i))) (kapT k (S (S i))) in
 b*V (tollL (lSz k (S i)))<=lG k (S i) D (D/2).
Proof.
 intros K L M4 B X D H V. destruct (lin3exv_dates.quarter u M4 ltac:(lia)) as (t & T3 & Eu & Eh & Et).
 assert (M8:(8<=D)%nat) by (unfold D,lin3e565_tail.thirdLength;apply Nat.div_le_lower_bound;lia).
 assert (A:b*V (22000*X^4)<=lG k (S i) D 0).
 { refine (mass_step k (S i) b _ _ K B H _). unfold D. rewrite Et,Eh,Eu. exact (lin3yb1_zero.mass_row k i t T3). }
 apply Z.le_trans with (81*lG k (S i) D 0).
 - pose proof (lin3h78_wide.toll_form _ (lin3e38_lvl.regPL k (S (S (S i))) ltac:(lia))) as T.
   rewrite lin3exv_rows.size_S in T. change (PL k (S (S i))) with (lSz k i) in T. fold X in T.
   refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ 81 ltac:(lia) A)).
   rewrite Z.mul_assoc, (Z.mul_comm 81 b), <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[exact B|].
   unfold V,lin3e27_geo.vL. pose proof (proj1 (lin3exv_rows.kap_small k (S (S i)) ltac:(clear - K;lia))) as P.
   pose proof (lin3e40_w4.lamT_ge (S (S i))) as L1.
   assert (C:tollL (lSz k (S i))<=81*(22000*X^4)) by (unfold lin3yb1_date.lSz;lia).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (lamT (S (S i))-1) ltac:(lia) C). lia.
 - unfold lin3yb1_date.lG. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k (S i) ltac:(lia)))|].
   pose proof (lin3w11_mass.lam_big (S (S i))) as L1. change (2^20) with 1048576 in L1.
   refine (Z.le_trans _ _ _ (gain_marks _ D ltac:(exact (Z.le_trans 3 1048576 _ ltac:(lia) L1)) ltac:(lia)) _).
   apply lin3e555_order.gain_order;[lia|lia|exact (lin3w11_rows.half_le D)|lia|apply Nat.div_le_lower_bound;lia].
Qed.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation dP := lin3e41_tow.dP.
Local Opaque lin3e227_upper.tollL.
Theorem rise k j : (6<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat ->
 let d:=rD k (S j) in let r:=rR k (S j) in let D:=rM k (S j) in
 tollL (dP d)<=rowPrice d r D.
Proof.
 intros K J M4 Lt d r D. pose proof (lin3xv6_kind.past_ceiling k j K ltac:(lia) Lt) as G.
 unfold lin3xv6_kind.top,lin3xv6_kind.price in G. rewrite (lin3xu0_row.row_size k j K ltac:(lia)) in G.
 pose proof (lin3e40_w4.lamT_ge (S j)) as L. pose proof (proj1 (lin3exv_rows.kap_small k (S j) ltac:(clear - K;lia))) as P.
 assert (H:1*((lamT (S j)-1)*4^Z.of_nat (lSz k j))<=8*lG k j (rU k j) (rU k j/2)).
 { unfold lin3yb1_date.lG,lin3yb1_date.lSz. rewrite <-(lin3exv_rows.row_mass_at k j _ _ _ _ (lin3xu0_row.row_is k j K ltac:(lia)) (lin3w11_rows.half_le _)).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (lamT (S j)-1) ltac:(lia) G). unfold rowPrice,valueAt in *. lia. }
 pose proof (above k j (rU k j) 1 K (lin3xw3_low.date_floor6 k j K ltac:(lia)) M4 (Z.le_0_1) H) as B.
 cbv zeta in B. change (thirdLength (rU k j)) with D in B. rewrite Z.mul_1_l in B. unfold lin3yb1_date.lG in B.
 pose proof (lin3xu0_row.row_is k (S j) K J) as R.
 rewrite <-(lin3exv_rows.row_mass_at _ _ _ _ D _ R (lin3w11_rows.half_le D)) in B.
 pose proof (lin3e586_gain.price_order (lamT (S (S j))) (kapT k (S (S j)))) as O.
 pose proof (lin3e40_w4.lamT_ge (S (S j))) as L1. unfold d,r. rewrite (lin3xu0_row.row_size k (S j) K J).
 exact (proj2 (O _ (rowPrice d r D) L1) B).
Qed.
End lin3xz2_num.

Module lin3xz5_up.
(* A tied row on the line pays if the preceding row stopped early at a date divisible by four and at least 49. The mass bound uses b = 16336. *)
Local Open Scope Z_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation lP := lin3yb1_date.lP.
Local Notation lG := lin3yb1_date.lG.
Local Notation lCeil := lin3yb1_date.lCeil.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation tollL := lin3e227_upper.tollL.
Lemma ceil_big k i : (7<=k)%nat -> 4^Z.of_nat (lSz k i)<=8*(lCeil k i+1).
Proof.
 intro K. unfold lin3yb1_date.lCeil,lin3yb1_date.lSz.
 pose proof (lin3w11_rows.top_room 1 _ _ ltac:(lia) (Nat2Z.is_nonneg _) (lin3w11_rows.size_pow _ (lin3w11_rows.size_ge k i ltac:(lia)))). lia.
Qed.
Theorem tie_pays k m i : (7<=k)%nat -> (49<=lU k m i)%nat -> (lU k m i mod 4=0)%nat -> (lU k m i<lM k m i)%nat -> lU k m (S i)=lM k m (S i) -> tollL (lSz k (S i))<=lP k (S i) (lU k m (S i)).
Proof.
 intros K L M4 Lt E. rewrite E. set (u:=lU k m i) in *.
 destruct (proj1 (proj2 (lin3yb1_date.date_line k m i))) as [D|D];fold u in D;[lia|].
 assert (H:16336*((lamT (S i)-1)*4^Z.of_nat (lSz k i))<=8*lG k i u (u/2)).
 { assert (V:16336*lin3e27_geo.vL (lamT (S i)) (kapT k (S i)) (lCeil k i+1)<=lG k i u (u/2)).
   { apply Z.nlt_ge. intro N. apply lin3yb1_date.x_lt in N. unfold lin3yb1_date.lP in D. lia. }
   pose proof (proj1 (lin3exv_rows.kap_small k (S i) ltac:(lia))) as P. pose proof (lin3e40_w4.lamT_ge (S i)) as L0.
   pose proof (Z.mul_le_mono_nonneg_l _ _ (lamT (S i)-1) ltac:(lia) (ceil_big k i K)).
   unfold lin3e27_geo.vL in V. lia. }
 pose proof (lin3xz2_num.above k i u 16336 ltac:(lia) L M4 ltac:(lia) H) as G.
 apply Z.nlt_ge. unfold lin3yb1_date.lP. intro N. apply lin3yb1_date.x_lt in N.
 exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ N G)).
Qed.
End lin3xz5_up.

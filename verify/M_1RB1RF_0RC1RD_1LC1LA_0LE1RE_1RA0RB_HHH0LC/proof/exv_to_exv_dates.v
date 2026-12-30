(* 3 former files, each a module of its old name. *)
From L3 Require lin3w11_mass lin3e35_kap.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import e210_to_e690_price e623_to_w03_size e556_to_i44_tape c5_to_xv5_slot e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e305_to_e311_small e311_to_e525_entry e318_to_i23_rows e37_to_e127_toti
 e39_to_w48_pow e495_to_e498_short e573_to_e601_four e726_to_xu2_inst e83_to_e105_model e9_to_e16_pi ex4_to_xp0_read exv_to_exv_law exv_to_zg_exit e38_to_e239_charge e445_to_i49_final xe2_to_xy4_adic.
Import ListNotations lin3e35_kap lin3e83_law.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xw9_base.
Import lin3e39_inst lin3e27_geo lin3e555_order lin3e549_second lin3e547_unit lin3e305_room
 lin3e305_transfer lin3e653_start lin3e304_many lin3e671_law lin3e668_law lin3e550_early.
Local Opaque lamT basePrice.
(* Count in quarter bits. A plain factor supplies 591, a marked
   one 599. Pairing leaves at most one plain factor unpaired.
   The entry band gives at least 578 bits. Reserve 18 to cover
   16*16336, leaving 560. Hence 2236 = 4*560 - 4, and at level
   five the test passes by just three quarter bits. *)
Lemma sufficient u p : 0<=p -> 4*p<=595*Z.of_nat u+2236 ->
 2^p<=2^560*gainAt (lamT 1) u (u/2).
Proof.
 intros P H. set (m:=(u/2)%nat). set (l:=lamT 1).
 assert (R:(m<=u /\ u<=2*m+1)%nat) by
   (unfold m;pose proof (Nat.div_mod u 2 ltac:(lia));pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
 refine (proj2 (Z.pow_le_mono_l_iff _ _ 4 (Z.pow_nonneg 2 p ltac:(lia)) _ eq_refl) _).
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|apply lin3w11_rows.gain_nn,lin3e40_w4.lamT_ge].
 - unfold gainAt. rewrite !Z.pow_mul_l,<-!Z.pow_mul_r by lia.
   refine (Z.le_trans _ (2^(560*4)* (2^(599*Z.of_nat m)*2^(591*Z.of_nat (u-m)))) _ _ _).
   + rewrite <-!Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
   + apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
     rewrite (Z.mul_comm (Z.of_nat m) 4),(Z.mul_comm (Z.of_nat (u-m)) 4),!Z.pow_mul_r by lia.
     apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;lia| |apply Z.pow_nonneg;lia|];
       (apply Z.pow_le_mono_l;split;[apply Z.pow_nonneg;lia|vm_compute;discriminate]).
Qed.

Theorem initial_price k u : (5<=k)%nat -> (4*P0K k<=595*u+2236)%nat ->
 16*16336*row_scale k 1<=worth k 0 u (u/2).
Proof.
 intros K H. pose proof (lin3e40_w4.lamT_ge 1) as L.
 pose proof (proj1 (entry_band k ltac:(lia))) as Price.
 set (g:=gainAt (lamT 1) u (u/2)).
 change (16*16336*row_scale k 1<=g*basePrice k).
 apply (Z.mul_le_mono_pos_r _ _ _ (proj1 (proj2 (initial_ratio k ltac:(lia))))).
 rewrite <-(Z.mul_assoc g). refine (Z.le_trans _ _ _ _
   (Z.mul_le_mono_nonneg_l _ _ g (lin3w11_rows.gain_nn _ _ _ L) Price)).
 rewrite Z.mul_shuffle0,Z.mul_assoc.
 apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos k 1);lia|].
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ (16*16336) ltac:(lia)
   (sufficient u (pK k) ltac:(unfold pK;lia) ltac:(unfold pK;lia))) _).
 rewrite Z.mul_assoc,Z.mul_comm. apply Z.mul_le_mono_nonneg_l;[apply lin3w11_rows.gain_nn,L|].
 refine (Z.le_trans _ (2^578) _ _ _);[vm_compute;discriminate|apply Z.pow_le_mono_r;lia].
Qed.
End lin3xw9_base.

Module lin3xw7_top.
Import lin3xw9_base lin3xw3_top lin3e39_inst lin3e304_many lin3e555_order lin3w11_rows.
Local Opaque lamT kapT.
Import lin3e641_seed lin3e641_rate lin3w11_mass.
Notation worth := lin3e653_start.worth.
Import lin3e653_start.
(* Bracket the threshold for every permitted scaling of the mass. *)
Lemma price_range k j c : (4<=k)%nat -> 1<=c<=16336 ->
 threshold k j<=c*threshold k j<=16*16336*lin3e305_room.row_scale k j.
Proof.
 intros K C. pose proof (lin3e311_kappa.threshold_bound k j (lin3i23_rows.all_constant k j K)).
 pose proof (lin3e305_room.threshold_room k j ltac:(lia)). nia.
Qed.
Local Open Scope nat_scope.
Lemma price_five : 4*P0K 5<=595*49+2236.
Proof. pose proof (lin3v05_band.p0_pow 5 ltac:(lia)) as P. change (4^5) with 1024 in P. lia. Qed.
(* Both endpoints contract by four under the child clock.
   At the last two rows the interval contains only 49 and 10. *)
Definition dated k U :=
 forall i,i+4<=k -> 65*4^(k-4-i)<=5*(U i+3)<=66*4^(k-4-i).
Theorem dates k c m :
 5<=k -> (1<=c<=16336)%Z -> start (k-4)<=S m -> dated k (stopAt k c m).
Proof.
 intros K C Root. set (U:=stopAt k c m). set (D:=dueAt k c m).
 assert (Pass:forall i,i+4<=k -> start (k-4-i)<=D i -> 65*4^(k-4-i)<=5*(U i+3)).
 { intros i I Due. apply Nat.nlt_ge. intro Bad.
   assert (Low:U i<start (k-4-i)) by (unfold start;lia).
   pose proof (proj1 (proj2 (stop_spec k c m i)) (Nat.lt_le_trans _ _ _ Low Due)) as Stop.
   rewrite start_age in Low. apply (Z.lt_irrefl (threshold k (S i))).
   refine (Z.le_lt_trans _ _ _ (proj1 (price_range k (S i) c ltac:(lia) C)) _).
   exact (Z.le_lt_trans _ _ _ Stop
     (covered_price k _ _ _ (U i) ltac:(lia) (budget k i ltac:(lia) I) ltac:(lia))). }
 intro i. induction i as [|i IH];intro I.
 - split.
   + apply Pass;[exact I|]. rewrite Nat.sub_0_r. exact Root.
   + rewrite Nat.sub_0_r. apply Nat.nlt_ge. intro Late. pose proof (lin3v05_band.p0_pow k ltac:(lia)).
     assert (E:4^k=256*4^(k-4)) by (change 256 with (4^4);rewrite <-Nat.pow_add_r;f_equal;lia).
     assert (F:4<=4^(k-4)) by (change (4^1<=4^(k-4));apply Nat.pow_le_mono_r;lia).
     pose proof (proj2 (proj2 (stop_spec k c m 0)) (U 0-1) ltac:(fold U;lia)) as Paid.
     exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Paid (Z.le_trans _ _ _
       (proj2 (price_range k 1 c ltac:(lia) C)) (initial_price k (U 0-1) K ltac:(lia))))).
 - specialize (IH ltac:(lia)). replace (k-4-i) with (S (k-4-S i)) in IH by lia. rewrite Nat.pow_succ_r' in IH.
   pose proof (proj1 (stop_spec k c m (S i))) as B. fold U D in B.
   assert (Due:65*4^(k-4-S i)<=5*(D (S i)+3)<=66*4^(k-4-S i)).
   { change (D (S i)) with (lin3e565_tail.thirdLength (U i)).
     unfold lin3e565_tail.thirdLength. pose proof (Nat.div_mod_eq (U i-9) 4).
     pose proof (Nat.mod_upper_bound (U i-9) 4 ltac:(lia)). lia. }
   split;[apply Pass;[exact I|unfold start;lia]|lia].
Qed.
(* The lighter line cannot stop earlier. The first unpaid turn
   determines the last call and the dates of all rows above it. *)
Import lin3h68_root lin3e549_bounds lin3e668_law.
Theorem calendar o k C : 5<=k -> firstOverL o k C ->
 let m:=finalCall C in
 dated k (stopAt k (seedFactor o) m) /\ stopAt k (seedFactor o) m 0<=m /\
 callDate m<C<=callDate (S m).
Proof.
 intros K Over m.
 assert (Low:lin3e671_law.rootDate k<=C).
 { apply Nat.nlt_ge. intro H. apply (proj2 Over).
   exact (Z.le_trans _ _ _ (proj1 (cost_window o k C ltac:(lia)))
     (proj1 (lin3e671_law.root_date k ltac:(lia)) C H)). }
 destruct (lin3v06_dates.root_growth k K) as [Pos Growth].
 assert (E:4^(k-4)=4*4^(k-5)) by (replace (k-4) with (S (k-5)) by lia;apply Nat.pow_succ_r').
 pose proof (Nat.div_mod_eq (C-12) 4) as Eq. pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)).
 change (C-12=4*m+(C-12) mod 4) in Eq.
 assert (Bound:53*4^(k-5)<=m+4) by lia.
 pose proof (dates k (seedFactor o) m K (factor_range o) ltac:(unfold start;lia)) as D.
 split;[exact D|]. specialize (D 0 ltac:(lia)). rewrite Nat.sub_0_r in D.
 unfold callDate. lia.
Qed.
End lin3xw7_top.

Module lin3exv_dates.
(* The root price determines marker zero on row two. *)
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e40_w4 lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e547_product lin3e555_order lin3e570_row
 lin3e573_order lin3w11_mass lin3w11_rows lin3exv_rows lin3exv_edge.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lamT kapT.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate.
Import lin3e9_unit lin3e38_lvl.
Theorem extra_root k d r : (6<=k)%nat -> account k (rootPrice false k) 0 d r ->
 (rootDate k mod 4=3)%nat -> linked k 0 (contact k) (valueAt d r (S (finalK k)) 0).
Proof.
 intros K A Mod. set (m:=finalK k).
 pose proof (proj2 (lin3e668_law.final_bounds k _ ltac:(lia) (lin3e671_law.root_date k ltac:(lia)))) as B.
 unfold lin3e549_bounds.callDate in B. fold m in B.
 assert (E:rootDate k=(4*S m+11)%nat) by (pose proof (Nat.div_mod (rootDate k) 4 ltac:(lia));lia).
 unfold lin3x05_guard.contact. cbv zeta. rewrite E.
 exact (proj1 (root_link false k (S m) _ ltac:(lia) (A (S m) 0%nat (Nat.le_0_l _)))).
Qed.
Lemma tops_ap k j : (4<=k)%nat -> 2*4^Z.of_nat (PL k (S (S j)))<=AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j ltac:(lia))). lia. Qed.
(* On either stack the root limit bounds marker zero at the last call. *)
Theorem cap_root b k m x' : (5<=k)%nat -> lin3h68_root.limitL b k (4*m+11) ->
 vL (lamT 1) (kapT k 1) x'=gainAt (lamT 1) m 0*rootPrice b k -> x'<=AP (PL k 2).
Proof.
 intros K Lim A. destruct (root_link b k m x' ltac:(lia) A) as (Lk & V).
 refine (Z.le_trans _ _ _ (next_quarter k 0 _ _ K Lk _) (tops_ap k 0 ltac:(lia))).
 apply (proj1 (lin3h68_root.full_limitL b k _)) in Lim. rewrite <-V in Lim.
 change (limitMass k) with (vL (lamT 0) (kapT k 0) (lin3e586_gain.ceiling (upperP k))) in Lim.
 apply (proj2 (lin3e586_gain.price_order _ _ _ _ (lamT_ge 0))) in Lim.
 unfold lin3e586_gain.ceiling in Lim.
 pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)).
 change (PL k 1) with (upperP k). lia.
Qed.
End lin3exv_dates.

(* 6 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory.
From L3 Require Import d0_to_e18_cycle e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e28_to_e28_merge e311_to_e525_entry e318_to_i23_rows
 e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e516_to_e581_gate e556_to_i44_tape e573_to_e601_four e702_to_xu6_ser
 e726_to_xu2_inst e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e83_to_e105_model e9_to_e16_pi.
From L3 Require lin3xx0_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.

Module lin3xe2_row.
(* Which front reads an odd slot. *)
Definition lowFront (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then lin3f27_link.FV else lin3f27_link.F1.
End lin3xe2_row.

Module lin3xu0_row.
(* Row j starts with row two at j = 0. The same descriptor, value,
   date and deadline cover the early rows and the later profiles.
   The row and price laws below hide those cases from the reader. *)
Import lin3e20_zone lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation isRow := lin3w11_rows.isRow.
Local Notation safeN := lin3w11_rows.safeN.
Local Notation plainRow := lin3e725_tag.plainRow.
Definition rD (k j:nat) : ldat := match j with 0 => lin3e437_six.secondD k | 1 => d4K k 0 0 0 | S (S z) => profile k z end.
Definition rR (k j:nat) : Z := match j with 0 => lin3e554_source.initialUpper k | 1 => lin3e566_law.thirdValue k 0 | S (S z) => amount k z end.
(* A row inherits the number of complete blocks at the parent's
   stopping date. The root supplies the first deadline. *)
Fixpoint rM (k j:nat) : nat :=
 match j with
 | 0 => S (finalK k)
 | S i => thirdLength (limitAt (rD k i) (rR k i) (rM k i))
 end.
Definition rU k j := limitAt (rD k j) (rR k j) (rM k j).
Theorem row_is k j : 6<=k -> j+4<=k -> isRow k j (rD k j) (rR k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3w11_rows.row_second k K).
 - exact (lin3w11_rows.row_third k K).
 - exact (lin3w11_rows.row_profile k z (lin3r_rules.le_4_6 _ K) ltac:(lia)).
Qed.
Lemma row_lam k j : 6<=k -> j+4<=k -> dlam (rD k j)=lamT (S j). Proof. intros K J. exact (proj1 (proj2 (row_is k j K J))). Qed.
Lemma row_kap k j : 6<=k -> j+4<=k -> dkap (rD k j)=kapT k (S j). Proof. intros K J. exact (proj1 (proj2 (proj2 (row_is k j K J)))). Qed.
Lemma row_size k j : 6<=k -> j+4<=k -> dP (rD k j)=PL k (S (S j)). Proof. intros K J. exact (proj1 (proj2 (proj2 (proj2 (row_is k j K J))))). Qed.
Theorem row_next_size k j : 6<=k -> S j+4<=k -> dP (rD k (S j))=Pnx (dP (rD k j)).
Proof. intros K J. rewrite (row_size k (S j) K J),(row_size k j K ltac:(lia)). reflexivity. Qed.
Theorem row_plain k j : 6<=k -> j+4<=k -> plainRow (rD k j) (rR k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e725_tag.plain_second k K).
 - exact (lin3e735_plain.plain_third k K).
 - exact (proj1 (proj2 (lin3f59_rows.profile_basic k z 0 (lin3r_rules.le_4_6 _ K) ltac:(lia)))).
Qed.
Lemma row_reg k j : 6<=k -> j+4<=k -> lin3e42_fast.RegA (dP (rD k j)).
Proof. intros K J. rewrite row_size by assumption. exact (lin3e42_fast.regA_PL k (S (S j)) ltac:(lia)). Qed.
Lemma row_wide k j : 6<=k -> j+4<=k -> 976<=dP (rD k j).
Proof. intros K J. exact (proj1 (proj1 (row_reg k j K J))). Qed.
Theorem row_rapid k j : 6<=k -> j+4<=k -> lin3e318_three.rapid (rD k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (proj2 (lin3e726_cap.second_ready k K)).
 - exact (lin3f57_third.third_rapid k ltac:(lia)).
 - exact (proj1 (lin3e658_general.broad_profile k z (lin3r_rules.le_4_6 _ K) ltac:(lia))).
Qed.
Theorem date_stop k j : 6<=k -> lin3e647_price.priceStop (rD k j) (rR k j) (rM k j) (rU k j).
Proof. intros _. exact (lin3e653_find.limit_spec _ _ _). Qed.
Lemma row_ceiling k j : 6<=k -> dM (rD k j)=lin3e586_gain.ceiling (dP (rD k j)).
Proof. intro K. destruct j as [|[|z]];reflexivity. Qed.
Lemma row_money k j : 6<=k -> (4*dM (rD k j)<=4^Z.of_nat (dP (rD k j)))%Z.
Proof.
 intro K. rewrite (row_ceiling k j K). unfold lin3e586_gain.ceiling. set (P:=dP (rD k j)).
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
Lemma row_fund k j : 6<=k -> j+4<=k -> forall i,i<rU k j -> lin3e570_row.rowFund (rD k j) (rR k j) i.
Proof.
 intros K J i I. destruct j as [|[|z]].
 - exact (lin3e596_link.regular_paid3 k (horizonX k) i ltac:(lia) (lin3e653_start.computed_second k K) I).
 - exact (lin3f58_third.third_funded k i K I).
 - destruct (lin3f59_rows.profile_basic k z (rM k (S (S z))) (lin3r_rules.le_4_6 _ K) ltac:(lia)) as (_ & _ & F).
   exact (F _ I).
Qed.
Theorem row_basic k j : 6<=k -> j+4<=k -> lin3f59_rows.basicRow (rD k j) (rR k j) (rU k j).
Proof.
 intros K J. exact (conj (row_reg k j K J) (conj (row_plain k j K J) (row_fund k j K J))).
Qed.
(* Readiness depends only on stopping at the same date. A paid
   slot can keep that date after its deadline is increased. *)
Lemma ready_at k j m : 6<=k -> j+4<=k ->
 lin3e647_price.priceStop (rD k j) (rR k j) m (rU k j) ->
 lin3e729_row.readyRow (rD k j) (rR k j) (S j) (rU k j) m.
Proof.
 intros K J Stop. destruct j as [|[|z]].
 - intro L. exact (proj2 (lin3e786_ready.second_ready k (horizonX k) m K
     (lin3e653_start.computed_second k K) (Nat.lt_le_incl _ _ L)) (Nat.lt_lt_succ_r _ _ L)).
 - exact (lin3e729_ready.ready_third k _ _ m K
     (lin3e653_start.computed_second k K) (lin3e653_start.computed_third k K)).
 - rewrite <-(lin3e653_find.limit_eq _ _ _ _ Stop).
   exact (lin3e729_ready.ready_higher k z _ (k-z-6) _ (lin3r_rules.le_4_6 _ K)
     ltac:(lia) (lin3e687_link.row_facts k z (k-z-6) ltac:(lia))).
Qed.
Theorem row_ready k j : 6<=k -> j+4<=k -> lin3e729_row.readyRow (rD k j) (rR k j) (S j) (rU k j) (rM k j).
Proof. intros K J. exact (ready_at k j _ K J (date_stop k j K)). Qed.

(* A test at date h keeps every price up to h under the ceiling. *)
Theorem row_safe k j h : 6<=k -> j+4<=k -> safeN k j h -> forall u,u<=h -> (rowPrice (rD k j) (rR k j) u<=dM (rD k j))%Z.
Proof.
 intros K J S0 u U. destruct (row_is k j K J) as (D & El & Ek & Ep & Em). pose proof (row_ceiling k j K) as M.
 set (d:=rD k j) in *. set (r:=rR k j) in *. clearbody d r.
 apply (proj2 (lin3e586_gain.price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (lin3e573_order.capital d (valueAt d r u (u/2))<lin3e27_geo.vL (dlam d) (dkap d) (dM d+1))%Z.
 rewrite lin3e573_order.mass_mark by (assumption || exact (lin3w11_rows.half_le u)). unfold lin3e573_order.capital. rewrite Em,M,Ep,El,Ek.
 refine (Z.le_lt_trans _ _ _ _ (lin3w11_rows.safe_core k j h ltac:(lia) S0)).
 apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k _ ltac:(lia)))|].
 apply lin3e555_order.gain_order;[apply lin3e40_w4.lamT_ge|exact (lin3w11_rows.half_le u)|exact (lin3w11_rows.half_le h)|exact U|apply Nat.Div0.div_le_mono;exact U].
Qed.

(* A price that reaches the toll is above the ceiling. *)
Lemma over_toll k j p : 6<=k -> j+4<=k -> (tollL (dP (rD k j))<=p)%Z -> (dM (rD k j)<p)%Z.
Proof. intros K J T. destruct (row_rapid k j K J) as (_ & _ & _ & A & B & _). lia. Qed.
End lin3xu0_row.

Module lin3xw3_top.
(* The two stacks share a geometric lower bound on the stopping
   dates. Each row establishes the next deadline from its own date. *)
(* Including the depth just above the final row gives 10, 49, 207,
   838, 3361, ... . Before rounding and subtracting three, the dates
   are exactly (841 / 64) * 4^d. Splitting off 13 keeps evaluation small. *)
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation dM := lin3e41_tow.dM.
Definition dateFloor d := 13*4^d+9*4^d/64-3.
Definition Lk d := dateFloor (S d).
Lemma scaled d :
 64*(dateFloor d+3)<=841*4^d<64*(dateFloor d+4).
Proof.
 unfold dateFloor. pose proof (Nat.pow_gt_lin_r 4 d ltac:(lia)).
 pose proof (Nat.div_mod_eq (9*4^d) 64). pose proof (Nat.mod_upper_bound (9*4^d) 64 ltac:(lia)). lia.
Qed.
Lemma floor_step d : thirdLength (dateFloor (S d))=dateFloor d.
Proof.
 pose proof (scaled d). pose proof (scaled (S d)) as A. rewrite Nat.pow_succ_r' in A.
 unfold thirdLength. pose proof (Nat.div_mod_eq (dateFloor (S d)-9) 4).
 pose proof (Nat.mod_upper_bound (dateFloor (S d)-9) 4 ltac:(lia)). lia.
Qed.

Definition NatLow (k:nat) : Prop :=
 Lk (k-5)<=rM k 0 /\ forall j,j+5<=k -> forall h,h<Lk (k-5-j) -> (rowPrice (rD k j) (rR k j) h<=dM (rD k j))%Z.

Lemma third_L d : thirdLength (Lk (S d))=Lk d.
Proof. exact (floor_step (S d)). Qed.
Lemma third_mono u v : u<=v -> thirdLength u<=thirdLength v.
Proof. intro H. unfold thirdLength. apply Nat.div_le_mono;lia. Qed.

(* limitAt: at least L when no date before L is over the ceiling; at most any date over the ceiling *)
Lemma limit_ge d r m L : L<=m -> (forall h,h<L -> (rowPrice d r h<=dM d)%Z) -> L<=limitAt d r m.
Proof.
 intros M H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec L u) as [G|G];[exact G|exfalso]. destruct E as [E|E];[lia|]. specialize (H u G). lia.
Qed.
Lemma limit_most d r m h : (dM d<rowPrice d r h)%Z -> limitAt d r m<=h.
Proof.
 intro H. destruct (lin3e653_find.limit_spec d r m) as (U & E & B). set (u:=limitAt d r m) in *. clearbody u.
 destruct (le_lt_dec u h) as [G|G];[exact G|exfalso]. specialize (B h G). lia.
Qed.
(* The two kinds of stack differ in how they price a visit. Once a
   lower bound reaches a row, they pass it to the next row alike. *)
Section Dates.
Variables (k:nat) (U D:nat->nat).
Hypothesis next : forall j,D (S j)=thirdLength (U j).
Theorem lift_bounds :
 Lk (k-5)<=D 0 ->
 (forall i,i+5<=k -> Lk (k-5-i)<=D i -> Lk (k-5-i)<=U i) ->
 forall i,i+5<=k -> Lk (k-5-i)<=U i.
Proof.
 intros First Pass i. induction i as [|i IH];intro I;apply (Pass _ I).
 - rewrite Nat.sub_0_r. exact First.
 - specialize (IH ltac:(lia)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
   rewrite next,<-third_L. exact (third_mono _ _ IH).
Qed.

End Dates.

Theorem low_all k : 6<=k -> NatLow k -> forall i,i+5<=k -> Lk (k-5-i)<=rU k i.
Proof.
 intros K (R0 & Lw). apply (lift_bounds k (rU k) (rM k) (fun _=>eq_refl) R0).
 intros i I H. unfold lin3xu0_row.rU. exact (limit_ge _ _ _ _ H (Lw i I)).
Qed.

Lemma Lk_three d : 3<=d -> 3361<=Lk d.
Proof.
 intro H. unfold Lk. pose proof (scaled (S d)).
 pose proof (Nat.pow_le_mono_r 4 4 (S d) ltac:(lia) ltac:(lia)) as A. change (4^4) with 256 in A. lia.
Qed.
End lin3xw3_top.

Module lin3xw4_res.
(* The seeds of the shorter child in every row j, from the row's residue alone.
   row_windowed : 6 <= k, j + 4 <= k, x of the residue of row j -> windowed P h x. *)
Import List lin3e9_unit lin3e9_inv lin3e41_tow lin3e38_lvl.
Local Notation rD := lin3xu0_row.rD.
Local Notation target := lin3e267_law.target.
Local Notation room := lin3e270_range.room.
Local Opaque mZ PL AP lin3e267_law.target.
Lemma target_wide k i : 3<=k -> (3*Z.of_nat (PL k (S (S i)))<=target k i)%Z.
Proof.
 intro K. assert (S0:(8*Z.of_nat (PL k (S (S i)))+8<=target k i)%Z).
 { induction i as [|i IH].
   - pose proof (lin3e40_w3.P3_u k K) as E. pose proof (lin3e269_middle.target_value k 0 K) as T.
     change (lin3e269_middle.powZ 10 0) with 1%Z in T. unfold lin3e269_middle.powZ in T. assert (0<4^Z.of_nat k)%Z by (apply Z.pow_pos_nonneg;lia). lia.
   - rewrite (lin3e41_fin.PL_S k (S (S i))). unfold lin3e20_zone.Pnx.
Local Transparent lin3e267_law.target.
cbn [lin3e267_law.target].
Local Opaque lin3e267_law.target.
lia. }
 lia.
Qed.
Lemma size_room k i : 3<=k -> i<=k+2 -> forall h,h<=lin3e270_range.span k i -> 3*h+4<=PL k (S (S i)).
Proof. intros K I h H. pose proof (lin3e40_w3.P3_ka k K) as A. pose proof (lin3e267_law.sizes_grow k i) as B. unfold lin3e270_range.span in H. lia. Qed.
(* the row's residue with a target that is large against the size *)
Definition seeded d := 3*dh d+4<=dP d /\ exists T q,room (dP d) (dh d) T /\ (AP (dP d)-(dc d-3)=T+q*mZ (dh d))%Z /\ (3*Z.of_nat (dP d)<=T)%Z.
Lemma seeded_from d P h c T q : dP d=P -> dh d=h -> dc d=c -> room P h T -> (AP P-(c-3)=T+q*mZ h)%Z -> (3*Z.of_nat P<=T)%Z -> 3*h+4<=P -> seeded d.
Proof. intros <- <- <- R E B S0. split;[exact S0|]. exact (ex_intro _ T (ex_intro _ q (conj R (conj E B)))). Qed.
Lemma seeded_two k : 6<=k -> seeded (rD k 0).
Proof.
 intro K.
 destruct (lin3e269_low.width_div (k+7) (PL k 2) ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [a A].
 pose proof (lin3e39_inst.land3_c3z k ltac:(lia)) as G.
 refine (seeded_from (rD k 0) (PL k 2) (k+7) (lin3e39_inst.c3z k mod mZ (k+7))%Z (target k 0) (2*a+lin3e39_inst.c3z k/mZ (k+7))%Z eq_refl eq_refl eq_refl (lin3e695_line.room_at k (k+7) 0 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) _ (target_wide k 0 ltac:(lia)) (size_room k 0 ltac:(lia) ltac:(lia) (k+7) ltac:(unfold lin3e270_range.span;lia))).
 change (AP (PL k 2)-(lin3e39_inst.c3z k-3)=2*mZ (PL k 2)+target k 0)%Z in G. rewrite A in G.
 rewrite Z.mul_add_distr_r,<-Z.mul_assoc,(Z.mul_comm (_ / _)). lia.
Qed.
Lemma seeded_three k : 6<=k -> seeded (rD k 1).
Proof.
 intro K. destruct (lin3e267_law.small_residue k (k+9) 1 ltac:(lia) (lin3e41_fin.Hj9 k ltac:(lia)) ltac:(pose proof (lin3e40_w3.P3_ka k ltac:(lia));lia)) as [q E].
 exact (seeded_from (rD k 1) (PL k 3) (k+9) (lin3e267_law.residue k (k+9) 1) (target k 1) q eq_refl eq_refl (lin3e41_fin.c4h_eq k)
  (lin3e695_line.room_at k (k+9) 1 ltac:(lia) ltac:(unfold lin3e270_range.span;lia)) E (target_wide k 1 ltac:(lia)) (size_room k 1 ltac:(lia) ltac:(lia) (k+9) ltac:(unfold lin3e270_range.span;lia))).
Qed.
Lemma seeded_prof k z : 6<=k -> z<=k -> seeded (rD k (S (S z))).
Proof.
 intros K J. destruct (lin3e645_wide.all_width k z (lin3r_rules.le_4_6 _ K) J) as [U V]. unfold lin3e581_range.childH in U,V. set (i:=lin3e584_row.rowIndex z) in *.
 destruct (lin3e267_law.small_residue k (lin3e270_range.span k i) i ltac:(lia) ltac:(lia) ltac:(lia)) as [q E].
 refine (seeded_from (rD k (S (S z))) (PL k (S (S i))) (lin3e270_range.span k i) (lin3e267_law.residue k (lin3e270_range.span k i) i) (target k i) q _ _ _ _ _ _ _).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact (lin3e270_range.in_range k i ltac:(lia)).
 - exact E.
 - exact (target_wide k i ltac:(lia)).
 - exact (size_room k i ltac:(lia) ltac:(unfold i,lin3e584_row.rowIndex;lia) _ (le_n _)).
Qed.
Theorem row_seeded k j : 6<=k -> j+4<=k -> seeded (rD k j).
Proof. intros K J. destruct j as [|[|z]];[exact (seeded_two k K)|exact (seeded_three k K)|exact (seeded_prof k z K ltac:(lia))]. Qed.
Lemma row_flags k j : dent (rD k j)=false /\ dk0 (rD k j)=dh (rD k j) /\ dD0 (rD k j)=(12*Z.of_nat (dP (rD k j))+16)%Z.
Proof. destruct j as [|[|z]];repeat split;reflexivity. Qed.
Local Open Scope Z_scope.
Theorem seeded_window d x : LvD d -> seeded d -> dent d=false -> dk0 d=dh d -> dD0 d=12*Z.of_nat (dP d)+16 -> x mod mZ (dh d)=dc d ->
 lin3e38_sz.RegSz (dP d) -> lin3xu2_seed.windowed (dP d) (dh d) x.
Proof.
 intros D (S3 & T & q & (R1 & R2 & R3 & R4) & E & Big) F1 F2 F3 X Rg. pose proof (proj1 Rg) as Big0. set (P:=dP d) in *. set (h:=dh d) in *.
 assert (W:lin3e28_merge.mwin false P h h (Z.to_N (lin3e772_index.chargeAt P (dc d) mod lin3e774_residue.scale (S (S h))))=true).
 { destruct D as (_ & _ & _ & _ & _ & _ & _ & W & _). rewrite F1,F2,F3 in W. exact W. }
 refine (lin3xu2_enter.windowed_residue P h x (dc d) _ X W).
 pose proof (mZ_pos h) as M0. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as V. rewrite X in V.
 assert (M4:lin3e774_residue.scale (S (S h))=4*mZ h) by (rewrite lin3e774_residue.scaleS;reflexivity).
 assert (MZ:mZ h=4*4^Z.of_nat h) by exact (mZ_4 h).
 destruct (lin3e774_residue.scale_div (S (S h)) P ltac:(clear - Big0 M0 P S3 h;lia)) as [v Sv].
 unfold lin3e269_middle.powZ in *. split;[lia|].
 exists (4*T+20),(q-x/mZ h-8*v). unfold lin3e774_residue.marginSize. change (lin3e774_residue.scale h) with (4^Z.of_nat h).
 split;[|repeat split;(clear - Big Big0 E M0 M4 MZ P R2 R4 X h;lia)].
 pose proof (lin3h78_wide.ap_form _ Rg) as A8. change (4^Z.of_nat P) with (lin3e774_residue.scale P) in A8.
 unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. rewrite M4. rewrite A8,Sv,M4 in E. rewrite Sv,M4. clear - Big Big0 E M0 M4 MZ P R2 R4 X h;lia.
Qed.
Theorem row_windowed k j x : (6<=k)%nat -> (j+4<=k)%nat -> x mod mZ (dh (rD k j))=dc (rD k j) -> lin3xu2_seed.windowed (dP (rD k j)) (dh (rD k j)) x.
Proof.
 intros K J X. destruct (row_flags k j) as (A & B & C).
 exact (seeded_window _ x (proj1 (lin3xu0_row.row_is k j K J)) (row_seeded k j K J) A B C X (proj1 (lin3xu0_row.row_reg k j K J))).
Qed.
End lin3xw4_res.

Module lin3xx1_num.
(* Elementary divisibility and comparisons used in the window bounds
   for the fee, lin3xy4_rest.thinL_none. *)
Import Znumtheory lin3b1_jump.
Local Open Scope Z_scope.
Lemma div_small D R : 0<D -> (D|R) -> -D<R<D -> R=0.
Proof. intros P [r E] B. subst R. assert (r=0) by nia. subst. ring. Qed.
Lemma four_mod3 n : 0<=n -> exists y,4^n=3*y+1.
Proof.
 intro N. pattern n. apply natlike_ind;[exists 0;reflexivity| |exact N].
 intros m M [y E]. exists (4*y+1). rewrite Z.pow_succ_r by exact M. lia.
Qed.
(* where 4^n sits against 2^V = 4^h *)
Lemma tri h n : 0<=h -> 0<=n -> (2^(2*h) | 4^n) \/ 4*4^n=2^(2*h) \/ 16*4^n<=2^(2*h).
Proof.
 intros H N. assert (E:2^(2*h)=4^h) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite E.
 destruct (Z_le_gt_dec h n) as [L|L].
 - left. replace n with (h+(n-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl.
 - destruct (Z.eq_dec h (n+1)) as [Q|Q].
   + right;left. rewrite Q,Z.pow_add_r by lia. change (4^1) with 4. ring.
   + right;right. replace h with (n+2+(h-n-2)) by lia. rewrite !Z.pow_add_r by lia. change (4^2) with 16.
     pose proof (Z.pow_pos_nonneg 4 (h-n-2) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 n ltac:(lia) N). nia.
Qed.
Lemma lp3 n : 3*Z.of_N (LpN n)=4^Z.of_nat (S n)-1.
Proof. pose proof (lin3e35_hcr.pow4_L n). lia. Qed.
End lin3xx1_num.

Module lin3xy4_adic.
(* The prices of every row are pinned 2-adically.
     cT k i (lin3e39_inst) is the fixed point of the row map of index i modulo 2^(16 a), 16 a <= pK k (fixed_all);
     lam_two  : 2^(16 * 2^i) divides lamT i;
     wd_fix, wd_cone : 3 cT k i + Wd k i = 0 modulo 2^V, and against P = PL k (S i): Wd = 0 mod 3, 19 P <= Wd <= P^2;  size_at, size_top : P in closed form.
   Pure integers. *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation cT := lin3e39_inst.cT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation pK := lin3e83_law.pK.
Lemma cT0 k : (3<=k)%nat -> 3*cT k 0+1192*4^Z.of_nat k+23=0.
Proof. intro K. change (cT k 0) with (lin3e38_k2.c2z k). unfold lin3e38_k2.c2z. pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as E. lia. Qed.
Theorem fixed_base k a : (6<=k)%nat -> 0<=a -> 16*a<=pK k -> (2^(16*a) | kapT k 0+(lamT 0-1)*cT k 0).
Proof.
 intros K A Ra. change (kapT k 0) with (lin3e38_k2.kap2K k). change (lamT 0) with lin3e27_geo.lam2. set (c:=cT k 0). pose proof (cT0 k ltac:(lia)) as C0. fold c in C0.
 destruct (lin3xx0_contact.kap_lin k c ltac:(lia)) as (CON & Con & Kl). rewrite Kl. apply Z.divide_mul_r.
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 pose proof (lin3xx0_contact.ident c _ _ _ _ _ _ CON _ Con Pu Cr) as Q.
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)) in *.
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by (clear - N;lia);apply lin3ex5_tie.pow2_div;(clear - A H;lia)).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;(clear - A C0 PKz Pb Pu Ra c;lia). - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 apply (Gauss _ 3);[|apply lin3xx0_root.odd_rel;[(clear - A B Big C0 PKz Pb Pu Ra c;lia)|reflexivity]].
 assert (E:3*(255*(c-4-CON)+10*lin3e35_hcr.crK k)=B) by (clear - B Big C0 PKz Pb Pu Q c;lia). rewrite E. exact Big.
Qed.
Theorem fixed_all k a : (6<=k)%nat -> 0<=a -> 16*a<=pK k -> forall i,(2^(16*a) | kapT k i+(lamT i-1)*cT k i).
Proof.
 intros K A Ra. induction i as [|i IH];[exact (fixed_base k a K A Ra)|].
 change (2^(16*a) | lin3e39_inst.kapLv (lamT i) (kapT k i) (PL k (S i))+(lin3e27_geo.lamNext (lamT i)-1)*(4+lin3e39_sz.CONL (PL k (S i))+10*cT k i)).
 generalize dependent (PL k (S i)). generalize dependent (cT k i). generalize dependent (kapT k i). generalize dependent (lamT i). intros l kp c IH n.
 rewrite lin3e39_inst.kapLv_form. apply Z.divide_mul_r. generalize (lin3e39_sz.CONL n). intro N.
 replace ((l-1)*(4+N+10*c-4-N)+10*kp) with (10*(kp+(l-1)*c)) by ring.
 apply Z.divide_mul_r. exact IH.
Qed.
Lemma lam_two i : (2^(16*2^Z.of_nat i) | lamT i).
Proof.
 induction i as [|i IH].
 - change (2^16 | lin3e27_geo.lam2). exists 1042441. reflexivity.
 - change (lamT (S i)) with ((lamT i*lin3e27_geo.muL (lamT i))^2). destruct IH as (q & E). set (D:=2^(16*2^Z.of_nat i)) in *.
   assert (T:2^(16*2^Z.of_nat (S i))=D*D) by (unfold D;rewrite <-Z.pow_add_r by (pose proof (Z.pow_nonneg 2 (Z.of_nat i) ltac:(clear;lia));(clear;lia));f_equal;rewrite Nat2Z.inj_succ,Z.pow_succ_r by (clear;lia);ring).
   rewrite T. exists ((q*lin3e27_geo.muL (lamT i))^2). rewrite E at 1. ring.
Qed.
Lemma lam_even i : Z.odd (lamT i-1)=true.
Proof.
 destruct (lam_two i) as (q & E). replace (16*2^Z.of_nat i) with (Z.succ (16*2^Z.of_nat i-1)) in E by lia. rewrite Z.pow_succ_r in E by lia.
 rewrite E. replace (q*(2*2^(16*2^Z.of_nat i-1))-1) with (2*(q*2^(16*2^Z.of_nat i-1)-1)+1) by ring. rewrite Z.odd_add,Z.odd_mul. reflexivity.
Qed.
(* The fixed point against the size.  coarse part of conl: its powers of four are 0 modulo 2^V *)
Definition Wd k : nat->Z := fix go i := match i with O => 1192*4^Z.of_nat k+23 | S i' => 10*go i'-54*Z.of_nat (PL k (S i'))-51 end.
Theorem wd_fix k V : (6<=k)%nat -> 0<=V -> V<=2*Z.of_nat (lin3e35_kap.PK k) -> forall i,(2^V | 3*cT k i+Wd k i).
Proof.
 intros K V0 Vp. induction i as [|i IH].
 - cbn [Wd]. pose proof (cT0 k ltac:(lia)) as E. replace (3*cT k 0+(1192*4^Z.of_nat k+23)) with 0 by lia. apply Z.divide_0_r.
 - change (2^V | 3*(4+lin3e39_sz.CONL (PL k (S i))+10*cT k i)+(10*Wd k i-54*Z.of_nat (PL k (S i))-51)). generalize dependent (Wd k i). generalize dependent (cT k i). intros c w IH.
   set (n:=PL k (S i)).
   assert (Pn:(lin3e35_kap.PK k<=n)%nat) by (unfold n;clear;induction i as [|i IH];[cbn;unfold lin3e20_zone.Pnx;lia|change (PL k (S (S i))) with (lin3e20_zone.Pnx (PL k (S i)));unfold lin3e20_zone.Pnx;lia]).
   pose proof (lin3e39_sz.CON_R n (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia))) (proj1 (proj2 (lin3e42_fast.regA_PL k (S i) ltac:(lia)))) (proj2 (proj2 (lin3e42_fast.regA_PL k (S i) ltac:(lia))))) as Cn.
   assert (G:forall q,(n<=q)%nat -> (2^V | 4^Z.of_nat q)) by (intros q Q;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   replace (3*(4+lin3e39_sz.CONL n+10*c)+(10*w-54*Z.of_nat n-51)) with (10*(3*c+w)+(-(48)*4^Z.of_nat (S n)-8*4^Z.of_nat (S (2*n+3))+2*4^Z.of_nat (S (2*n+4)))) by lia.
   apply Z.divide_add_r;[apply Z.divide_mul_r;exact IH|]. apply Z.divide_add_r;[apply Z.divide_sub_r|];apply Z.divide_mul_r;apply G;lia.
Qed.
Theorem size_at k i : (3<=k)%nat -> 3*Z.of_nat (PL k i)+8=4^Z.of_nat i*(46*4^Z.of_nat k-8).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu. change (PL k 0) with (lin3e35_kap.PK k). change (4^Z.of_nat 0) with 1. lia.
 - change (PL k (S i)) with (lin3e20_zone.Pnx (PL k i)). unfold lin3e20_zone.Pnx. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wd_cone k : (6<=k)%nat -> forall i,let P:=Z.of_nat (PL k (S i)) in (exists m,0<=m /\ Wd k i=3*m) /\ 19*P<=Wd k i /\ Wd k i<=P*P /\ 1000<=P.
Proof.
 intro K. induction i as [|i IH];intro P.
 - pose proof (size_at k 1 ltac:(lia)) as S1. change (4^Z.of_nat 1) with 4 in S1. fold P in S1. set (u:=4^Z.of_nat k) in *.
   assert (U:4096<=u) by (unfold u;change 4096 with (4^6);apply Z.pow_le_mono_r;lia).
   destruct (lin3xx1_num.four_mod3 (Z.of_nat k) ltac:(lia)) as (y & Ey). fold u in Ey. cbn [Wd]. fold u.
   assert (P1:1192*u+23<=P*P) by (apply (Z.le_trans _ (2000*P));[lia|apply Z.mul_le_mono_nonneg_r;lia]).
   split;[exists (1192*y+405);lia|]. lia.
 - cbv zeta in IH. destruct IH as ((m & M0 & Em) & A & B & C). revert Em A B. change (Wd k (S i)) with (10*Wd k i-54*Z.of_nat (PL k (S i))-51). generalize (Wd k i). intros w Em A B.
   assert (E:P=4*Z.of_nat (PL k (S i))+8) by (unfold P;change (PL k (S (S i))) with (lin3e20_zone.Pnx (PL k (S i)));unfold lin3e20_zone.Pnx;lia).
   set (p:=Z.of_nat (PL k (S i))) in *. split;[exists (10*m-18*p-17);lia|]. split;[lia|]. split;[|lia]. rewrite E. lia.
Qed.
Theorem size_top k i : (3<=k)%nat -> Z.of_nat (PL k i)<=2^(2*(Z.of_nat k+Z.of_nat i)+4).
Proof.
 intro K. pose proof (size_at k i K) as E. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^4) with 16. rewrite Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i) ltac:(lia) ltac:(lia)).
 replace (4^Z.of_nat i*(46*4^Z.of_nat k-8)) with (46*(4^Z.of_nat k*4^Z.of_nat i)-8*4^Z.of_nat i) in E by ring.
 assert (0<=4^Z.of_nat k*4^Z.of_nat i) by (apply Z.mul_nonneg_nonneg;(clear - H H0;lia)). lia.
Qed.
End lin3xy4_adic.

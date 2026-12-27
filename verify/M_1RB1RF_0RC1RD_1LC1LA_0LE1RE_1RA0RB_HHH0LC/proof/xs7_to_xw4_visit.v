(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret d31_to_e16_pi e110_to_h08_path e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e185_to_e650_third e20_to_ex5_tie e221_to_e613_wide e229_to_e549_four e232_to_e493_land e239_to_e506_start e259_to_i38_budget e267_to_e581_range
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e549_to_i12_two e565_to_exv_law e585_to_e684_depth e586_to_e762_edge e644_to_e648_wide
 e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_e698_second e697_to_h22_four
 e725_space_to_space e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e766_to_xt2_walk e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall
 e83_to_e89_tokj exv_to_exv_rows f17_to_h93_rows f56_to_xe5_cut h32_to_x21_row i04_to_v06_grow i04_to_x47_face m1_to_m2_reent v18_to_xf4_cut
 w12_to_w14_rootg w41_to_xt7_root xd0_to_zg_restnum.
From L3 Require lin3xw7_clock.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation limitAt := lin3e653_find.limitAt.

Module lin3xs7_true.
(* The dates of the rows as functions of the level k and the row i alone: rowN k i (i = 0 is row two). row_step: a row's date from the date of the row
   below it; row_deadline: it is at most the deadline which that row sets. *)
Import lin3e221_loop lin3e699_guard lin3w48_fast lin3y03_num.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Definition rowN (k i:nat) : nat := match i with
 | 0 => lin3e653_start.horizonX k | 1 => lin3e653_start.horizonY k | 2 => lin3e653_site.fourthAge k
 | S (S (S j)) => limitAt (lin3e584_row.profile k (S j)) (lin3e584_plan.amount k (S j)) (lin3e765_back.indexAge k j) end.
(* The recursion in i: row i+1 is cut off at the first date over its price, or at the deadline set by row i *)
Definition rowDeck (k i:nat) := match i with
 | 0 => (lin3e437_six.secondD k,lin3e554_source.initialUpper k) | 1 => (lin3e41_fin.d4K k 0 0 0,lin3e566_law.thirdValue k 0)
 | S (S j) => (lin3e584_row.profile k j,lin3e584_plan.amount k j) end.
Theorem row_step k i : rowN k (S i)=limitAt (fst (rowDeck k (S i))) (snd (rowDeck k (S i))) (thirdLength (rowN k i)).
Proof.
 destruct i as [|[|[|j]]];cbn [rowN rowDeck fst snd].
 - unfold lin3e653_start.horizonY. reflexivity.
 - unfold lin3e653_site.fourthAge. reflexivity.
 - unfold lin3e765_back.indexAge. cbn [lin3e764_clock.ordinary fst]. reflexivity.
 - rewrite lin3i04_ten.index_step. reflexivity.
Qed.
Theorem row_deadline k i : rowN k (S i)<=thirdLength (rowN k i).
Proof. rewrite row_step. exact (proj1 (lin3e653_find.limit_spec _ _ _)). Qed.
End lin3xs7_true.

Module lin3xu0_row.
(* One description of every row.  Row j (j = 0 is row two, j = 1 row three, j = 2+z the row profile k z), level k; both variables.
   The files before this one have four different names for rows two, three, four and the later ones; here they are one family rD k j, rR k j (descriptor and start value), rU k j (date), rM k j (deadline),
   and every fact a row law needs is one theorem in j: row_is, row_basic, row_ready, row_clear, row_date.  The four cases are opened here and nowhere else.
   rBig k j is the only number that still depends on the case (how large a date must be for the thin case of a row to be excluded). *)
Import lin3e20_zone lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin lin3e9_unit.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation isRow := lin3w11_rows.isRow.
Local Notation safeN := lin3w11_rows.safeN.
Local Notation plainRow := lin3e725_tag.plainRow.
Definition rD (k j:nat) : ldat := match j with 0 => lin3e437_six.secondD k | 1 => d4K k 0 0 0 | S (S z) => profile k z end.
Definition rR (k j:nat) : Z := match j with 0 => lin3e554_source.initialUpper k | 1 => lin3e566_law.thirdValue k 0 | S (S z) => amount k z end.
Definition rU (k j:nat) : nat := lin3xs7_true.rowN k j.
Definition rM (k j:nat) : nat := match j with 0 => S (finalK k) | S i => thirdLength (rU k i) end.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma deck_is k j : lin3xs7_true.rowDeck k j=(rD k j,rR k j). Proof. destruct j as [|[|j]];reflexivity. Qed.
(* The names in the earlier files. *)
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3i38_kept.cutFields lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span lin3e584_row.profile.
Lemma up_date k i : rU k (S (S i))=lin3xe2_rows.ud k i. Proof. destruct i as [|i];reflexivity. Qed.
Lemma up_dead k i : rM k (S (S i))=lin3xe2_rows.md k i.
Proof. destruct i as [|i];[reflexivity|]. rewrite lin3xe2_rows.md_next,<-up_date. reflexivity. Qed.
Theorem date_step k j : rU k (S j)=limitAt (rD k (S j)) (rR k (S j)) (rM k (S j)).
Proof. pose proof (lin3xs7_true.row_step k j) as E. rewrite deck_is in E. exact E. Qed.
Theorem row_is k j : 6<=k -> j+4<=k -> isRow k j (rD k j) (rR k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3w11_rows.row_second k K).
 - exact (lin3w11_rows.row_third k K).
 - exact (lin3w11_rows.row_profile k z K ltac:(lia)).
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
 - exact (proj1 (proj2 (proj2 (lin3f59_rows.profile_basic k z 0 K ltac:(lia))))).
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
 - exact (proj1 (proj2 (lin3e658_general.broad_profile k z K ltac:(lia)))).
Qed.
(* The one law of a row's date: the last date the price allows before the deadline (row two too: its deadline is the root's last call + 1) *)
Local Notation returnFields := lin3e729_caller.returnFields.
Theorem date_is k j : 6<=k -> rU k j=limitAt (rD k j) (rR k j) (rM k j).
Proof.
 intro K. destruct j as [|j];[|exact (date_step k j)].
 destruct (lin3e786_ready.second_ready k (horizonX k) (finalK k) K (lin3e653_start.computed_second k K) (lin3v18_second.horizon_final k K)) as (P & _).
 symmetry. exact (lin3e653_find.limit_eq _ _ _ _ P).
Qed.
Theorem date_stop k j : 6<=k -> lin3e647_price.priceStop (rD k j) (rR k j) (rM k j) (rU k j).
Proof. intro K. rewrite (date_is k j K). exact (lin3e653_find.limit_spec _ _ _). Qed.
Lemma row_ceiling k j : 6<=k -> dM (rD k j)=lin3e586_gain.ceiling (dP (rD k j)).
Proof. intro K. destruct j as [|[|z]];reflexivity. Qed.
Lemma row_money k j : 6<=k -> (4*dM (rD k j)<=4^Z.of_nat (dP (rD k j)))%Z.
Proof.
 intro K. rewrite (row_ceiling k j K). unfold lin3e586_gain.ceiling. set (P:=dP (rD k j)).
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
Lemma row_lined k j : 6<=k -> j+4<=k -> lin3e695_drop.linedUp (rD k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e695_line.second_lined k K).
 - exact (lin3e695_line.third_lined k K).
 - exact (lin3e695_line.profiles_lined k z K ltac:(lia)).
Qed.
Lemma row_fund k j : 6<=k -> j+4<=k -> forall i,i<rU k j -> lin3e570_row.rowFund (rD k j) (rR k j) i.
Proof.
 intros K J i I. destruct j as [|[|z]].
 - exact (lin3e596_link.regular_paid3 k (horizonX k) i ltac:(lia) (lin3e653_start.computed_second k K) I).
 - exact (lin3f58_third.third_funded k i K I).
 - destruct (lin3f59_rows.profile_basic k z (rM k (S (S z))) K ltac:(lia)) as (_ & _ & _ & _ & _ & F). apply F.
   change (limitAt (profile k z) (amount k z) (rM k (S (S z)))) with (limitAt (rD k (S (S z))) (rR k (S (S z))) (rM k (S (S z)))). rewrite <-(date_is k (S (S z)) K). exact I.
Qed.
Theorem row_basic k j : 6<=k -> j+4<=k -> lin3f59_rows.basicRow (rD k j,rR k j,rU k j,rM k j,returnFields (rD k j) (rR k j) (rU k j)).
Proof.
 intros K J. exact (conj eq_refl (conj (row_reg k j K J) (conj (row_plain k j K J) (conj (row_money k j K) (conj (row_lined k j K J) (row_fund k j K J)))))).
Qed.
Theorem row_ready k j : 6<=k -> j+4<=k -> lin3e729_row.readyRow (rD k j) (rR k j) (S j) (rU k j) (rM k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (proj2 (lin3e786_ready.second_ready k (horizonX k) (finalK k) K (lin3e653_start.computed_second k K) (lin3v18_second.horizon_final k K))).
 - exact (lin3e729_ready.ready_third k _ _ K (lin3e653_start.computed_second k K) (lin3e653_start.computed_third k K)).
 - rewrite (date_is k (S (S z)) K). destruct z as [|i].
   + exact (lin3e729_ready.ready_higher k 0 _ (k-6) _ _ K ltac:(lia) (lin3e648_initial.fourth_facts6 k (k-6) ltac:(lia)) (fun _=>eq_refl)).
   + exact (lin3e729_ready.ready_higher k (S i) _ (k-S i-6) _ _ K ltac:(lia) (lin3e763_facts.generated_facts k (S i) (k-S i-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))).
Qed.
Lemma row_marked k j : 6<=k -> j+4<=k -> rU k j<rM k j -> lin3e695_turn.markedFrom (rD k j) (rR k j) (rU k j).
Proof. intros K J L. exact (proj2 (proj2 (proj2 (proj2 (proj2 (row_ready k j K J L)))))). Qed.
Lemma row_digit k j : 6<=k -> j+4<=k -> ((dkap (rD k j)+(dlam (rD k j)-1)*dc (rD k j)) mod lin3e9_inv.mZ (dh (rD k j))=0)%Z.
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e41_fin.hres3_T k ltac:(lia)).
 - exact (lin3e41_fin.hres4_T k ltac:(lia)).
 - rewrite Z.add_comm. exact (proj2 (proj2 (proj2 (proj2 (lin3e648_wide.profiles k z K ltac:(lia)))))).
Qed.
Theorem row_clear k j u : 6<=k -> j+4<=k -> 2*(16*k+80)<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof.
 intros K J B. exact (proj1 (lin3i43_lean.lean_any _ _ k (S j) u K ltac:(lia) (row_size k j K J) (row_lam k j K J) (row_kap k j K J) (row_plain k j K J) (row_rapid k j K J) ltac:(lia))).
Qed.

(* A test at date h keeps every price up to h under the ceiling. *)
Theorem row_safe k j h : 6<=k -> j+4<=k -> safeN k j h -> forall u,u<=h -> (rowPrice (rD k j) (rR k j) u<=dM (rD k j))%Z.
Proof.
 intros K J S0 u U. destruct (row_is k j K J) as (D & El & Ek & Ep & Em). pose proof (row_ceiling k j K) as M.
 set (d:=rD k j) in *. set (r:=rR k j) in *. clearbody d r.
 apply (proj2 (lin3e586_gain.price_strict _ (dkap d) _ _ (proj1 (proj2 D)))).
 change (lin3e573_order.capital d (valueAt d r u (u/2))<lin3e27_geo.vL (dlam d) (dkap d) (dM d+1))%Z.
 rewrite lin3e573_order.mass_mark by (assumption || exact (lin3w11_rows.half_le u)). unfold lin3e573_order.capital. rewrite Em,M,Ep,El,Ek.
 refine (Z.le_lt_trans _ _ _ _ (lin3w11_rows.safe_core k j h K S0)).
 apply Z.mul_le_mono_nonneg_r;[exact (Z.lt_le_incl _ _ (lin3w11_mass.massR_pos k _ ltac:(lia)))|].
 apply lin3e555_order.gain_order;[apply lin3e40_w4.lamT_ge|exact (lin3w11_rows.half_le u)|exact (lin3w11_rows.half_le h)|exact U|apply Nat.Div0.div_le_mono;exact U].
Qed.
(* The date of any row, cut by its price *)
Theorem row_date k j h : 6<=k -> j+4<=k -> S h<=rM k j -> safeN k j h -> (dM (rD k j)<rowPrice (rD k j) (rR k j) (S h))%Z -> rU k j=S h.
Proof.
 intros K J L A P. rewrite (date_is k j K). apply lin3e653_find.limit_eq. split;[exact L|]. split;[right;exact P|]. intros i I. exact (row_safe k j h K J A i ltac:(lia)).
Qed.

(* the two ways a price passes the ceiling: the toll is paid, or the price is a quarter of a top *)
Lemma over_toll k j p : 6<=k -> j+4<=k -> (tollL (dP (rD k j))<=p)%Z -> (dM (rD k j)<p)%Z.
Proof. intros K J T. destruct (row_rapid k j K J) as (_ & _ & _ & A & B & _). lia. Qed.
Lemma over_quarter k j p : 6<=k -> j+4<=k -> (4^Z.of_nat (dP (rD k j))<=4*p)%Z -> (dM (rD k j)<p)%Z.
Proof.
 intros K J T. rewrite (row_ceiling k j K). unfold lin3e586_gain.ceiling. set (P:=dP (rD k j)) in *.
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
End lin3xu0_row.

Module lin3xw3_low.
(* Every row date is at least 49, at every level k >= 6 and for every row j = 0 .. k-5. The top row's price stays under its ceiling to date 48
   (lin3v06_grow.top_age), and a row's date is at most thirdLength of the date below it (lin3xs7_true.row_deadline), so the row below is at least 4*49+9.
   Hence the case row_low of lin3xv6_kind never occurs (no_low13). *)
(* the row index j+2 is topAge k j of lin3v06_grow *)
Local Notation rU := lin3xu0_row.rU.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Lemma top_is k j : lin3v06_grow.topAge k j=rU k (2+j).
Proof. destruct j as [|i];reflexivity. Qed.

(* a row is at least 4 n + 9 when the row above it is at least n (n >= 1) *)
Lemma below_room k j n : 1<=n -> n<=rU k (S j) -> 4*n+9<=rU k j.
Proof.
 intros N H. pose proof (lin3xs7_true.row_deadline k j) as D. change (lin3xs7_true.rowN k (S j)) with (rU k (S j)) in D.
 change (lin3xs7_true.rowN k j) with (rU k j) in D. unfold thirdLength in D.
 assert (A:n<=(rU k j-9)/4) by lia. assert (B:4*n<=4*((rU k j-9)/4)) by lia.
 pose proof (Nat.mul_div_le (rU k j-9) 4). lia.
Qed.

Theorem top_floor k z : k=z+7 -> 49<=rU k (k-5).
Proof.
 intro K. pose proof (lin3v06_grow.top_age k z K) as T. rewrite top_is in T. replace (k-5) with (2+z) by lia. exact T.
Qed.

(* every row from the top down: at least 49 *)
Theorem date_floor k z j : k=z+7 -> j+5<=k -> 49<=rU k j.
Proof.
 intros K J. assert (G:forall i,i<=k-5 -> 49<=rU k (k-5-i)).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. exact (top_floor k z K).
   - specialize (IH ltac:(lia)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
     pose proof (below_room k (k-5-S i) 49 ltac:(lia) IH). lia. }
 replace j with (k-5-(k-5-j)) by lia. apply G. lia.
Qed.
Lemma six_zero : 205<=rU 6 0.
Proof. exact (proj1 (lin3e653_start.six_limit _ (lin3e653_start.computed_second 6 (le_n _)))). Qed.
Lemma six_one : 49<=rU 6 1.
Proof.
 destruct (lin3xu0_row.date_stop 6 1 (le_n _)) as (_ & [E|D] & _).
 - rewrite E. cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. pose proof six_zero. apply Nat.div_le_lower_bound;lia.
 - destruct (le_lt_dec 49 (rU 6 1)) as [H|H];[exact H|exfalso].
   assert (T:lin3w11_tests.safeT 6 1 (BinInt.Z.of_nat 48) (lin3e83_law.pK 6)=true) by (vm_compute;reflexivity).
   pose proof (lin3xu0_row.row_safe 6 1 48 (le_n _) ltac:(lia) (lin3w11_tests.safe_test 6 1 48 (BinInt.Z.of_nat 48) _ (le_n _) eq_refl eq_refl T) (rU 6 1) ltac:(lia)). lia.
Qed.
Theorem date_floor6 k j : 6<=k -> j+5<=k -> 49<=rU k j.
Proof.
 intros K J. destruct (Nat.eq_dec k 6) as [->|N];[|exact (date_floor k (k-7) j ltac:(lia) J)].
 destruct j as [|[|j]];[pose proof six_zero;lia|exact six_one|lia].
Qed.

(* The case row_low never holds. *)
Theorem no_low13 k z j : k=z+7 -> j+5<=k -> ~rU k j<13.
Proof. intros K J L. pose proof (date_floor k z j K J). lia. Qed.
End lin3xw3_low.

Module lin3xw7_ready.
(* Every row is ready at every date it can have.
   floor52 : rU k j + 3 >= 52 * 4^(k-5-j) (the top row is >= 49, and each row is >= 4 * (the row above) + 9).
   row_lean6 : the four lean facts of lin3i43_lean.lean_any (clearOK, paidOK, midOK, leanOK) hold for row j at every date u >= rU k j, by
   lin3xw7_clock.lean_fast with s = 13 * 4^(k-5-j) dates: 8k+64+8(j+1) <= 8 * 2^(j+1) * s because 2^(j+1) * 4^(k-5-j) >= 2^(k-4). *)
Local Notation rU := lin3xu0_row.rU.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Theorem floor52 k z j : k=z+7 -> j+5<=k -> 52*4^(k-5-j)<=rU k j+3.
Proof.
 intros K J. assert (G:forall i,i<=k-5 -> 52*4^i<=rU k (k-5-i)+3).
 { intro i. induction i as [|i IH];intro I.
   - rewrite Nat.sub_0_r. pose proof (lin3xw3_low.top_floor k z K). cbn. lia.
   - specialize (IH ltac:(lia)). replace (k-5-i) with (S (k-5-S i)) in IH by lia.
     pose proof (lin3xw3_low.date_floor k z (S (k-5-S i)) K ltac:(lia)) as F.
     pose proof (lin3xw3_low.below_room k (k-5-S i) (rU k (S (k-5-S i))) ltac:(lia) (le_n _)). rewrite Nat.pow_succ_r'. lia. }
 replace j with (k-5-(k-5-j)) at 2 by lia. apply G. lia.
Qed.
Theorem floor52_6 k j : 6<=k -> j+5<=k -> 52*4^(k-5-j)<=rU k j+3.
Proof.
 intros K J. destruct (Nat.eq_dec k 6) as [->|N];[|exact (floor52 k (k-7) j ltac:(lia) J)].
 destruct j as [|[|j]];[pose proof lin3xw3_low.six_zero;change (4^(6-5-0)) with 4;lia|pose proof lin3xw3_low.six_one;change (4^(6-5-1)) with 1;lia|lia].
Qed.

Lemma lin_pow6 m : 16*(m+6)+32<=104*2^(m+2).
Proof. induction m as [|m IH];[cbn;lia|]. replace (S m+2) with (S (m+2)) by lia. rewrite Nat.pow_succ_r'. lia. Qed.

Lemma room k j : 6<=k -> j+5<=k -> 8*k+64+8*S j<=8*2^S j*(13*4^(k-5-j)).
Proof.
 intros K J. assert (E:2^S j*4^(k-5-j)=2^(S j+2*(k-5-j))) by (rewrite Nat.pow_add_r,Nat.pow_mul_r;reflexivity).
 assert (M:2^(k-4)<=2^(S j+2*(k-5-j))) by (apply Nat.pow_le_mono_r;lia).
 pose proof (lin_pow6 (k-6)) as L. replace (k-6+6) with k in L by lia. replace (k-6+2) with (k-4) in L by lia.
 assert (A:8*2^S j*(13*4^(k-5-j))=104*(2^S j*4^(k-5-j))) by ring. lia.
Qed.

Theorem row_lean6 k j u : 6<=k -> j+5<=k -> rU k j<=u ->
 lin3f56_lean.clearOK (rD k j) (rR k j) u /\ lin3f27_link.paidOK (rD k j) (rR k j) u /\ lin3f27_link.midOK (rD k j) (rR k j) u /\ lin3f27_link.leanOK (rD k j) (rR k j) u.
Proof.
 intros K J U. assert (K7:6<=k) by lia. pose proof (floor52_6 k j K J) as F. pose proof (lin3xw3_low.date_floor6 k j K J) as F49.
 assert (P1:1<=4^(k-5-j)) by (pose proof (Nat.pow_nonzero 4 (k-5-j) ltac:(discriminate));lia).
 exact (lin3xw7_clock.lean_fast (rD k j) (rR k j) k (S j) u (13*4^(k-5-j)) K7 ltac:(lia) (lin3xu0_row.row_size k j K7 ltac:(lia))
   (lin3xu0_row.row_lam k j K7 ltac:(lia)) (lin3xu0_row.row_kap k j K7 ltac:(lia)) (lin3xu0_row.row_plain k j K7 ltac:(lia))
   (lin3xu0_row.row_rapid k j K7 ltac:(lia)) (room k j K7 J) ltac:(lia) ltac:(lia)).
Qed.

Theorem row_clear6 k j u : 6<=k -> j+5<=k -> rU k j<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof. intros K J U. exact (proj1 (row_lean6 k j u K J U)). Qed.
Theorem bound_auto k z j : k=z+7 -> j+5<=k -> 32*k+163<=52*4^(k-5-j) -> 2*(16*k+80)<=rU k j.
Proof. intros K J B. pose proof (floor52 k z j K J). lia. Qed.
End lin3xw7_ready.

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
 pose proof (lin3e39_inst.land3_c3z k ltac:(lia)) as G. pose proof (Z.div_mod (lin3e39_inst.c3z k) (mZ (k+7)) ltac:(pose proof (mZ_pos (k+7));lia)) as V.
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
 intros K J. destruct (lin3e645_wide.all_width k z K J) as [U V]. unfold lin3e581_range.childH in U,V. set (i:=lin3e584_row.rowIndex z) in *.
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

Module lin3xw4_visit.
(* A row visited deep: the climber passes the slot marker, lands at size P - 1 and falls into the fee.  Any row, no level.
   deepRow back  : the row at its last date m; back P x g R is what the visit makes of the slot (six gap, fee g) over R
   deep_turn / deep_visit : any shape `back` that is a walk (deepWalk), so one proof for both shapes:
     strip S i  : highBack P i  (form index i a variable: (512 - 160/4^(i+1)) X < 15 A <= (512 - 40/4^(i+1)) X)
     whole train: leanBack P i  (15 A > 512 X and the train falls whole after i drops: fellAll)
   The visit asks x >= toll P - toll (P-1) + 9 P + 102, that is x >= 8 X + 9 P + 99.  Below that (AP = 8 X - 3 P - 12 up) the landing at size P - 1 does not exist: `sliver`. *)
Import List lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix
 lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e666_tail lin3e674_clock lin3r_rules
 lin3b2_rle lin3e20_zone lin3e34_tr lin3e732_parent lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge
 lin3e257_budget lin3e647_price lin3e729_slots lin3e729_row lin3e729_caller lin3e716_iter lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place
 lin3e766_growth lin3e766_turn lin3e766_roll.
Local Notation highBack := lin3xu2_row.highBack.
Local Notation leanBack := lin3xu2_row.leanBack.
Local Notation highScan := lin3xu2_row.highScan.
Local Notation enoughSlot := lin3e776_enough.enoughSlot.
Local Opaque rowPrice.
Definition deepSlot (back:nat->Z->N->list run->list run) (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,_,a,b):=v in
 match a with Some g => back P x g (runsB P b T) | None => [] end.
Definition deepRow back (d:ldat) r u m T : list run := afterPasses d r (S u) (u/2) m (deepSlot back d (rowPrice d r u) (returnFields d r u) T).
Definition landing P (x:Z) : Prop := (AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1))%Z.
(* ---- any price below the toll: the marker, the scan up to the slot, the turn and the row of visits after it; the two ways past the slot (landing, or price at most AP) are cases *)
Local Transparent valueAt.
Definition deepWalk d r u (back:nat->Z->N->list run->list run) : Prop := forall g R,enoughSlot (dP d) g ->
 walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,None)] R [(passGaps d r (S u) (u/2),None,None)] (back (dP d) (valueAt d r u (u/2)) g R).
Section Any.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Top : (x<tollL P)%Z.
Lemma half : h<=u. Proof. pose proof (Nat.Div0.mul_div_le u 2). lia. Qed.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (lin3e664_prefix.usable d r u V) as (M & _). destruct (lt_dec (wideMarker d r u) h) as [J|J];[|lia].
 pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia.
Qed.
Lemma now_bounds i : i<h -> (dlo d<=valueAt d r u i<=AP P)%Z.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & _ & B). rewrite mark_half in B. exact (B i). Qed.
Lemma new_intact : intact d r (S u) h.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & N & _). rewrite mark_half in N. exact N. Qed.
Theorem any_scan : durable d r u -> intact d r u h -> 1<=u -> let rs:=saved d r u h in let a:=rowIn d r u in
 (forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z) /\ Forall (fun v=>(dlo d<=v<=AP P)%Z) rs /\ Forall (lin3xu2_row.paidAt d) (saved d r (S u) h) /\
 lin3e34_tr.newL P a rs<>[] /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros Long Old U1 rs a. pose proof V as (D & Rg & Cap & Low). pose proof half as Hu. pose proof (proj1 Rg) as Big. pose proof D as (_ & _ & _ & LO & _ & Gap0 & _).
 destruct (solid_record d r u h D Old Hu) as [Last Rest]. fold a in Last,Rest.
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,ledger,tagged. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   split;[exact (lin3e669_align.floor_value d r (u-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (u-1) i u i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) (proj2 (now_bounds i ltac:(lia)))). }
 assert (Gap:forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z).
 { intros v Hv. pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia. }
 assert (E:List.map lin3e9_inv.gz (passGaps d r u h)=List.map (lin3e8_arith.gOut (KR P)) rs).
 { unfold passGaps,lin3e11_inv.gapsOf. fold rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold lin3e9_inv.gz,lin3e8_arith.gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:lin3e34_tr.newL P a rs=lin3e8_arith.trR (KR P) a (List.map lin3e9_inv.gz (passGaps d r u h))) by (rewrite E;reflexivity).
 assert (LP:lin3e525_tick.lastPaid P a rs=x) by (unfold lin3e525_tick.lastPaid;rewrite NL,lin3e8_arith.trR_last;exact Last).
 assert (RL:removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h).
 { rewrite NL,Rest. unfold saved,ledger,tagged. replace (S u-1) with u by lia. reflexivity. }
 split;[exact Gap|]. split;[exact B|]. split;[|split;[|exact (conj LP RL)]].
 - unfold saved,ledger,tagged. replace (S u-1) with u by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   pose proof (now_bounds i ltac:(lia)) as N0. split;[exact N0|]. exact (Long u i (le_n _) ltac:(lia) N0).
 - rewrite NL. intro Z0. pose proof (lin3e8_arith.trR_length (KR P) (List.map lin3e9_inv.gz (passGaps d r u h)) a) as Len. rewrite Z0 in Len. discriminate.
Qed.
Theorem any_turn back j g b T : deepWalk d r u back -> enoughSlot P g ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,b)] T w Y /\ kept d r (S u) h Y w (deepSlot back d x (j,sixGap P,Some g,b) T).
Proof.
 intros W Fee. exists [(passGaps d r (S u) h,@None N,@None N)],(back P x g (runsB P b T)). split;[exact (W g (runsB P b T) Fee)|]. split;[exact new_intact|reflexivity].
Qed.
End Any.
Definition slotEnough P (v:fields) : Prop := let '(_,_,a,_):=v in match a with Some g => enoughSlot P g | None => False end.
Lemma even_slot d r u : 9<=u -> u mod 2=0 -> exists j g b,returnFields d r u=(j,sixGap (dP d),Some g,b).
Proof.
 intros U9 E. destruct (lin3e565_tail.third_tail u U9) as (T1 & T2).
 assert (Pu:u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) \/ u=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+3).
 { pose proof (Nat.div_mod_eq u 2) as Du. unfold lin3e565_seed.thirdDate in *. lia. }
 destruct Pu as [Pu|Pu];[rewrite (lin3e767_fund.phase_one d r u Pu)|rewrite (lin3e768_prior.phase_three d r u Pu)];do 3 eexists;reflexivity.
Qed.
Theorem any_visit back A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> (x<tollL P)%Z -> u mod 2=0 -> 9<=u -> deepWalk d r u back -> slotEnough P (returnFields d r u) ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (deepRow back d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Top Ev U9 Wk Fee Start (Pres & View & Tail).
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View,Tail in Old. fold P in Old. change (runsZ (Pnx P) [] R) with R in Old.
 unfold deepRow. fold x. destruct (even_slot d r u U9 Ev) as (j & g & b & F). rewrite F in Old,Fee|-*. cbn [slotEnough] in Fee.
 destruct (any_turn d r u V Rap Top back j g b R Wk Fee) as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,b)] R).
 { unfold P at 1. rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig Lo) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u) Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
Section Scan.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Long : durable d r u.
Hypothesis Line : linedUp d.
Hypothesis Dig : markedFrom d r u.
Hypothesis Old : intact d r u h.
Hypothesis U1 : 1<=u.
Hypothesis Hw : dh d<=P-1.
Hypothesis Ld : landing P x.
Theorem row_scan : let rs:=saved d r u h in let a:=rowIn d r u in
 highScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros rs a. pose proof Ld as ((Pr1 & B0) & Lo & Hi). destruct (any_scan d r u V Rap B0 Long Old U1) as (Gap & B & Pd & _ & LP & RL). fold rs a in B,LP,RL.
 split;[|exact (conj LP RL)]. pose proof V as (D & Rg & _). pose proof half as Hu. pose proof (proj1 Rg) as Big. pose proof D as (_ & _ & _ & LO & _).
 pose proof (proj1 (lin3e672_budget.two_landings P Rg)) as AP0. pose proof (proj1 Line) as W.
 pose proof W as (_ & _ & Ud & _). pose proof (lin3e695_drop.digit_bound d W) as Ub. pose proof (N2Z.is_nonneg (lin3e15_ucls.ub (dcl d))) as Ub0.
 pose proof (lin3xu2_inst.high_land d x W ltac:(lia) Hw (Dig u h (le_n _) (le_n _))) as Land. cbv zeta in Land.
 assert (Rz:lin3e15_cross.RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1))).
 { split.
   - unfold lin3e15_ucls.RloG. lia.
   - pose proof (lin3e38_sz.AP_R P Rg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1. pose proof (lin3e17_law.LpN_Z (P-1)) as L1. lia. }
 specialize (Land Rz).
 unfold highScan,lin3xu2_row.highScan. rewrite LP,RL. split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[exact B|]. split;[exact Pd|]. split;[lia|exact Land].
Qed.
Hypothesis H2 : (2<=dh d).
Theorem strip_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> lin3xu2_core.onStrip P (S i) x -> deepWalk d r u (fun P=>highBack P i).
Proof.
 intros J W On g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.high_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W On Fee).
Qed.
Theorem train_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P x)%Z ->
 (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) -> deepWalk d r u (fun P=>leanBack P i).
Proof.
 intros J W Hi Fell g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.lean_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W Hi Fell).
Qed.
End Scan.
Theorem deep_turn d r u (V:viable d r) (Rap:rapid d) (U1:1<=u) (Hw:dh d<=dP d-1) (Ld:landing (dP d) (valueAt d r u (u/2))) : forall back j g b T,deepWalk d r u back -> enoughSlot (dP d) g ->
 exists w Y,walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[sixGap (dP d)],Some g,b)] T w Y /\ kept d r (S u) (u/2) Y w (deepSlot back d (valueAt d r u (u/2)) (j,sixGap (dP d),Some g,b) T).
Proof. exact (any_turn d r u V Rap (proj2 (proj1 Ld))). Qed.
Theorem deep_visit back A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> dh d<=P-1 -> landing P x -> u mod 2=0 -> 9<=u -> deepWalk d r u back -> slotEnough P (returnFields d r u) ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (deepRow back d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Hw Ld. exact (any_visit back A d r i u m R z c Flex Walk U Ready Lo (proj2 (proj1 Ld))).
Qed.
End lin3xw4_visit.

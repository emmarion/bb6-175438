(* lin3xu0_row (stage lin3xu0, ROWGEN): ONE DESCRIPTION OF EVERY ROW.  Row j (j = 0 is row two, j = 1 row three, j = 2+z the row profile k z), level k; both variables.
   The early files define rows two, three, four and the later ones by four different names; here they are ONE family rD k j, rR k j (descriptor and start value), rU k j (date), rM k j (deadline),
   and every fact a row law needs is ONE theorem in j: row_is, row_basic, row_ready, row_clear, row_date.  The four cases are opened here and nowhere else.
   rBig k j is the only number that still depends on the case (how large a date must be for the thin case of a row to be excluded). *)
From L3 Require lin3xe2_row lin3e555_order lin3e549_normal lin3v18_second lin3e566_law lin3e40_l3 lin3h32_band lin3w48_c_w18_two lin3e648_wide lin3f27_fold lin3e695_line lin3f58_third lin3w11_mass lin3e9_inv lin3i43_cut lin3w07_sharp lin3e38_lvl lin3e39_inst lin3e42_fast lin3e437_six lin3e549_normal lin3e550_first lin3e554_source lin3e565_tail lin3e566_law lin3e570_row lin3e573_order lin3e584_plan lin3e584_row lin3e586_gain lin3e591_orbit lin3e596_link lin3e597_cut lin3e644_row
 lin3e647_price lin3e648_initial lin3e650_second lin3e653_find lin3e653_site lin3e653_start lin3e658_general lin3e659_bound lin3e664_prefix lin3e665_align lin3e668_law lin3e671_law lin3e695_drop lin3e695_line lin3e695_turn lin3e698_second lin3e722_price lin3e725_tag lin3e726_cap lin3e729_caller lin3e729_ready
 lin3e729_row lin3e735_plain lin3e763_facts lin3e765_back lin3e786_ready lin3f26_base lin3f56_lean lin3f57_third lin3f58_third lin3f59_rows lin3f62_scale lin3h95_scale lin3i04_ten lin3i12_fee lin3i43_lean lin3i49_rows lin3w11_rows lin3w01_ties lin3xe2_rows lin3xs7_true lin3e318_three lin3e227_upper lin3e9_unit lin3e257_measured lin3e223_place.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_lvl lin3e39_inst lin3e41_tow lin3e41_fin lin3e9_unit.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation isRow := lin3w11_rows.isRow.
Local Notation safeN := lin3w11_rows.safeN.
Local Notation plainRow := lin3e725_tag.plainRow.
Definition rD (k j:nat) : ldat := match j with 0 => lin3e437_six.secondD k | 1 => d4K k 0 0 0 | S (S z) => profile k z end.
Definition rR (k j:nat) : Z := match j with 0 => lin3e554_source.initialUpper k | 1 => lin3e566_law.thirdValue k 0 | S (S z) => amount k z end.
Definition rU (k j:nat) : nat := lin3xs7_true.rowN k j.
Definition rM (k j:nat) : nat := match j with 0 => S (finalK k) | S i => thirdLength (rU k i) end.
Definition rBig (k j:nat) : nat := match j with 0 | 1 => 8*k+64 | _ => 8*k+64+8*S j end.
Lemma deck_is k j : lin3xs7_true.rowDeck k j=(rD k j,rR k j). Proof. destruct j as [|[|j]];reflexivity. Qed.
(* the names of the older files *)
Lemma up_date k i : rU k (S (S i))=lin3xe2_rows.ud k i. Proof. destruct i as [|i];reflexivity. Qed.
Lemma up_dead k i : rM k (S (S i))=lin3xe2_rows.md k i.
Proof. destruct i as [|i];[reflexivity|]. rewrite lin3xe2_rows.md_next,<-up_date. reflexivity. Qed.
Theorem date_step k j : rU k (S j)=limitAt (rD k (S j)) (rR k (S j)) (rM k (S j)).
Proof. pose proof (lin3xs7_true.row_step k j) as E. rewrite deck_is in E. exact E. Qed.
Theorem row_is k j : 7<=k -> j+4<=k -> isRow k j (rD k j) (rR k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3w11_rows.row_second k K).
 - exact (lin3w11_rows.row_third k K).
 - exact (lin3w11_rows.row_profile k z K ltac:(lia)).
Qed.
Lemma row_lam k j : 7<=k -> j+4<=k -> dlam (rD k j)=lamT (S j). Proof. intros K J. exact (proj1 (proj2 (row_is k j K J))). Qed.
Lemma row_kap k j : 7<=k -> j+4<=k -> dkap (rD k j)=kapT k (S j). Proof. intros K J. exact (proj1 (proj2 (proj2 (row_is k j K J)))). Qed.
Lemma row_size k j : 7<=k -> j+4<=k -> dP (rD k j)=PL k (S (S j)). Proof. intros K J. exact (proj1 (proj2 (proj2 (proj2 (row_is k j K J))))). Qed.
Theorem row_next_size k j : 7<=k -> S j+4<=k -> dP (rD k (S j))=Pnx (dP (rD k j)).
Proof. intros K J. rewrite (row_size k (S j) K J),(row_size k j K ltac:(lia)). reflexivity. Qed.
Theorem row_plain k j : 7<=k -> j+4<=k -> plainRow (rD k j) (rR k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e725_tag.plain_second k K).
 - exact (lin3e735_plain.plain_third k K).
 - exact (proj1 (proj2 (proj2 (lin3f59_rows.profile_basic k z 0 K ltac:(lia))))).
Qed.
Lemma row_reg k j : 7<=k -> j+4<=k -> lin3e42_fast.RegA (dP (rD k j)).
Proof. intros K J. rewrite row_size by assumption. exact (lin3e42_fast.regA_PL k (S (S j)) ltac:(lia)). Qed.
Lemma row_wide k j : 7<=k -> j+4<=k -> 976<=dP (rD k j).
Proof. intros K J. exact (proj1 (proj1 (row_reg k j K J))). Qed.
Theorem row_rapid k j : 7<=k -> j+4<=k -> lin3e318_three.rapid (rD k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (proj2 (lin3e726_cap.second_ready k K)).
 - exact (lin3f57_third.third_rapid k ltac:(lia)).
 - exact (proj1 (proj2 (lin3e658_general.broad_profile k z K ltac:(lia)))).
Qed.
Local Notation returnFields := lin3e729_caller.returnFields.
(* THE ONE LAW OF A ROW'S DATE: the last date the price allows before the deadline (row two too: its deadline is the root's last call + 1) *)
Theorem date_is k j : 7<=k -> rU k j=limitAt (rD k j) (rR k j) (rM k j).
Proof.
 intro K. destruct j as [|j];[|exact (date_step k j)].
 destruct (lin3e786_ready.second_ready k (horizonX k) (finalK k) K (lin3e653_start.computed_second k K) (lin3v18_second.horizon_final k K)) as (P & _).
 symmetry. exact (lin3e653_find.limit_eq _ _ _ _ P).
Qed.
Theorem date_stop k j : 7<=k -> lin3e647_price.priceStop (rD k j) (rR k j) (rM k j) (rU k j).
Proof. intro K. rewrite (date_is k j K). exact (lin3e653_find.limit_spec _ _ _). Qed.
Lemma row_ceiling k j : 7<=k -> dM (rD k j)=lin3e586_gain.ceiling (dP (rD k j)).
Proof. intro K. destruct j as [|[|z]];reflexivity. Qed.
Lemma row_money k j : 7<=k -> (4*dM (rD k j)<=4^Z.of_nat (dP (rD k j)))%Z.
Proof.
 intro K. rewrite (row_ceiling k j K). unfold lin3e586_gain.ceiling. set (P:=dP (rD k j)).
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.
Lemma row_lined k j : 7<=k -> j+4<=k -> lin3e695_drop.linedUp (rD k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e695_line.second_lined k K).
 - exact (lin3e695_line.third_lined k K).
 - exact (lin3e695_line.profiles_lined k z K ltac:(lia)).
Qed.
Lemma row_fund k j : 7<=k -> j+4<=k -> forall i,i<rU k j -> lin3e570_row.rowFund (rD k j) (rR k j) i.
Proof.
 intros K J i I. destruct j as [|[|z]].
 - exact (lin3e596_link.regular_paid3 k (horizonX k) i ltac:(lia) (lin3e653_start.computed_second k K) I).
 - exact (lin3f58_third.third_funded k i K I).
 - destruct (lin3f59_rows.profile_basic k z (rM k (S (S z))) K ltac:(lia)) as (_ & _ & _ & _ & _ & F). apply F.
   change (limitAt (profile k z) (amount k z) (rM k (S (S z)))) with (limitAt (rD k (S (S z))) (rR k (S (S z))) (rM k (S (S z)))). rewrite <-(date_is k (S (S z)) K). exact I.
Qed.
Theorem row_basic k j : 7<=k -> j+4<=k -> lin3f59_rows.basicRow (rD k j,rR k j,rU k j,rM k j,returnFields (rD k j) (rR k j) (rU k j)).
Proof.
 intros K J. exact (conj eq_refl (conj (row_reg k j K J) (conj (row_plain k j K J) (conj (row_money k j K) (conj (row_lined k j K J) (row_fund k j K J)))))).
Qed.
Theorem row_ready k j : 7<=k -> j+4<=k -> lin3e729_row.readyRow (rD k j) (rR k j) (S j) (rU k j) (rM k j).
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (proj2 (lin3e786_ready.second_ready k (horizonX k) (finalK k) K (lin3e653_start.computed_second k K) (lin3v18_second.horizon_final k K))).
 - exact (lin3e729_ready.ready_third k _ _ K (lin3e653_start.computed_second k K) (lin3e653_start.computed_third k K)).
 - rewrite (date_is k (S (S z)) K). destruct z as [|i].
   + exact (lin3e729_ready.ready_higher k 0 _ (S (k-7)) _ _ K ltac:(lia) (lin3e648_initial.fourth_facts k (k-7) ltac:(lia)) (fun _=>eq_refl)).
   + exact (lin3e729_ready.ready_higher k (S i) _ (k-S i-6) _ _ K ltac:(lia) (lin3e763_facts.generated_facts k (S i) (k-S i-6) ltac:(lia) ltac:(lia)) (fun H=>ltac:(discriminate H))).
Qed.
Lemma row_marked k j : 7<=k -> j+4<=k -> rU k j<rM k j -> lin3e695_turn.markedFrom (rD k j) (rR k j) (rU k j).
Proof. intros K J L. exact (proj2 (proj2 (proj2 (proj2 (proj2 (row_ready k j K J L)))))). Qed.
Lemma row_digit k j : 7<=k -> j+4<=k -> ((dkap (rD k j)+(dlam (rD k j)-1)*dc (rD k j)) mod lin3e9_inv.mZ (dh (rD k j))=0)%Z.
Proof.
 intros K J. destruct j as [|[|z]].
 - exact (lin3e41_fin.hres3_T k ltac:(lia)).
 - exact (lin3e41_fin.hres4_T k ltac:(lia)).
 - rewrite Z.add_comm. exact (proj2 (proj2 (proj2 (proj2 (lin3e648_wide.profiles k z K ltac:(lia)))))).
Qed.
Theorem row_clear k j u : 7<=k -> j+4<=k -> 2*(16*k+80)<=u -> lin3f56_lean.clearOK (rD k j) (rR k j) u.
Proof.
 intros K J B. exact (proj1 (lin3i43_lean.lean_any _ _ k (S j) u K ltac:(lia) (row_size k j K J) (row_lam k j K J) (row_kap k j K J) (row_plain k j K J) (row_rapid k j K J) ltac:(lia))).
Qed.
(* everything a row law may use, in the form of lin3xe2_row *)
Theorem row_ready2 k j : 7<=k -> j+4<=k -> rU k j<rM k j -> 2*(16*k+80)<=rU k j -> lin3xe2_row.ready (rD k j) (rR k j) (rU k j) (S j).
Proof.
 intros K J L B. unfold lin3xe2_row.ready.
 split;[exact (row_reg k j K J)|]. split;[exact (row_plain k j K J)|]. split;[exact (row_money k j K)|]. split;[exact (row_lam k j K J)|].
 split;[exact (row_rapid k j K J)|]. split;[exact (row_lined k j K J)|]. split;[exact (row_marked k j K J L)|]. split;[exact (row_digit k j K J)|].
 split;[lia|]. split;[exact (row_fund k j K J)|exact (row_clear k j (S (rU k j)) K J ltac:(lia))].
Qed.
(* A test at date h keeps every price up to h under the ceiling (rows two and three had their own theorem). *)
Theorem row_safe k j h : 7<=k -> j+4<=k -> safeN k j h -> forall u,u<=h -> (rowPrice (rD k j) (rR k j) u<=dM (rD k j))%Z.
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
(* THE DATE OF ANY ROW, CUT BY ITS PRICE *)
Theorem row_date k j h : 7<=k -> j+4<=k -> S h<=rM k j -> safeN k j h -> (dM (rD k j)<rowPrice (rD k j) (rR k j) (S h))%Z -> rU k j=S h.
Proof.
 intros K J L A P. rewrite (date_is k j K). apply lin3e653_find.limit_eq. split;[exact L|]. split;[right;exact P|]. intros i I. exact (row_safe k j h K J A i ltac:(lia)).
Qed.
(* AND CUT BY ITS DEADLINE *)
Theorem row_tie k j h : 7<=k -> j+4<=k -> rM k j=S h -> safeN k j h -> rU k j=rM k j.
Proof.
 intros K J L A. rewrite (date_is k j K) at 1. apply lin3e653_find.limit_eq. split;[apply le_n|]. split;[left;reflexivity|]. intros i I. exact (row_safe k j h K J A i ltac:(lia)).
Qed.
(* the two ways a price passes the ceiling: the toll is paid, or the price is a quarter of a top *)
Lemma over_toll k j p : 7<=k -> j+4<=k -> (tollL (dP (rD k j))<=p)%Z -> (dM (rD k j)<p)%Z.
Proof. intros K J T. destruct (row_rapid k j K J) as (_ & _ & _ & A & B & _). lia. Qed.
Lemma over_quarter k j p : 7<=k -> j+4<=k -> (4^Z.of_nat (dP (rD k j))<=4*p)%Z -> (dM (rD k j)<p)%Z.
Proof.
 intros K J T. rewrite (row_ceiling k j K). unfold lin3e586_gain.ceiling. set (P:=dP (rD k j)) in *.
 pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(lia)). lia.
Qed.

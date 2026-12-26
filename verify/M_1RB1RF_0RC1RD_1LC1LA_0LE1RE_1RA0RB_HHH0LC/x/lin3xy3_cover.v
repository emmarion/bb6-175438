(* lin3xy3_cover (stage lin3xy3, by hand): ROOT_occ_one IS EMPTY AS A GAP: at every line level the occupied root at C = 1 mod 4 with x <= AP has a root law.
   law_one6      : lin3ya7_roots.law_second for a price up to 6 X (there 4 X);
   law_wide_one  : 16 X < A, 15 A <= 352 X   : the arrival of lin3xt1_lroot (it always reached 352 X), the slot of lin3xy3_slot;
   law_mid_one   : 112 X < 15 A, A < 8 X + 3 P + 12 : the arrival of lin3xy3_mid (ordinary merge visit), the same slot;
   law_ladder    : 352 X < 15 A, x <= AP     : lin3xy3_ladder;
   occ_one_law   : the three together.   root_cover_one : lin3yb1_root.root_cover without ROOT_occ_one.   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3yb1_root lin3yb1_own lin3xy3_scan lin3xy3_mid lin3xy3_slot lin3xy3_ladder lin3xt1_lroot lin3xt1_lscan lin3ya7_roots lin3ya7_step lin3yb1_mnum lin3e772_index lin3e774_residue lin3e773_lower lin3e257_measured lin3e259_index lin3e573_order lin3e9_unit lin3h15_e504_hist lin3h17_e546_gate lin3h70_root lin3h78_wide lin3h92_meter lin3x03_mid lin3x08_plug lin3x08_ready lin3w09_root lin3w09_rect lin3e38_lvl lin3xs6_z_x14_rootg lin3i42_link lin3xs6_z_x07_lend lin3f27_link lin3e729_slots.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lx := lin3yb1_mnum.lx.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation charge k x := (lin3e772_index.chargeAt (upperP k) x).
Local Notation rootLaw := lin3ya7_step.rootLaw.
Local Opaque lin3h68_root.rootDateL lin3h92_meter.lastTurnL.
Theorem law_one6 n m : 7<=level n -> (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) -> lin3x08_ready.rootReady n (S (4*m+13)) -> lin3w09_root.rootPart n m (S (4*m+13)) (lin3x03_mid.cutRow n m 2) ->
 (lx (level n) (4*m+13)<=6*X (level n))%Z -> exists h Br f,rootLaw n m (S (4*m+13)) h Br (f,3).
Proof.
 intros K Lim Rd Rp Low. destruct (lin3xy3_slot.line_slot n m K Lim Low) as (Sl & Fr). do 3 eexists.
 refine (lin3ya7_roots.law_slot n m _ _ _ Rd Rp Sl Fr _). rewrite lin3xs6_z_x14_rootg.mark_s. unfold lin3yb1_mnum.lx in Low. rewrite lin3xs6_z_x14_rootg.mark_c in Low.
 apply (lin3ya7_roots.tags_first n _ _ K);[clear;lia|]. intros j J.
 destruct (lin3h70_root.bottom_readyL true (level n) K) as [V _]. pose proof V as (D & _ & Cap & _).
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order _ _ (4*m+13) j (4*m+13) (2*m+7) D Cap ltac:(clear - J;lia) ltac:(clear;lia) (le_n _) ltac:(clear - J;lia)) _).
 pose proof (proj1 (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as S9. change (lin3e38_lvl.PL (level n) 1) with (upperP (level n)) in S9.
 pose proof (lin3h78_wide.ap_form (upperP (level n)) (lin3e38_lvl.regPL (level n) 1 ltac:(clear - K;lia))) as A. rewrite A.
 pose proof (lin3w09_rect.four_big (upperP (level n)) ltac:(clear - S9;lia)) as F.
 revert Low F S9. generalize (lin3e573_order.valueAt (lin3e257_measured.lowD (level n) 3) (@lin3h15_e504_hist.due true (level n) 0) (4*m+13) (2*m+7)) (X (level n)) (upperP (level n)). clear. intros. lia.
Qed.
Section One.
Variables (n m:nat).
Local Notation k := (level n).
Local Notation C := (4*m+13).
Hypothesis K : 7<=k.
Hypothesis HD : k<=16*m+43.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Late : S C<lin3h92_meter.lastTurnL k.
Hypothesis Room : forall Q,Q<C -> lin3h05_origin.roomAtO true n Q.
Lemma date2 : lin3x03_mid.cutDate m 2=S C. Proof. unfold lin3x03_mid.cutDate. lia. Qed.
Theorem law_wide_one : (8*X k+3*Z.of_nat (upperP k)+12<=charge k (lx k C))%Z -> (15*charge k (lx k C)<=352*X k)%Z -> exists h Br f,rootLaw n m (S C) h Br (f,3).
Proof.
 intros Lo Hi. destruct (lin3yb1_mnum.lx_nums k C K F ltac:(lia)) as (_ & _ & _ & _ & N0).
 assert (Ba:lin3xt1_lroot.bandAt n m).
 { split;[exact (proj1 F)|]. split;[exact (proj2 F)|]. split;[|lia]. split;[exact (lin3x08_plug.odd_one m)|]. split;[exact N0|right;split;[exact Lo|exact Hi]]. }
 pose proof (lin3xt1_lroot.band_ready_at n m K Ba) as Rd. pose proof (lin3xt1_lroot.root_band n m K HD Ba Room) as Rp. rewrite date2 in Rd,Rp.
 apply (law_one6 n m K (proj1 F) Rd Rp). unfold lin3e772_index.chargeAt in Hi. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
Qed.
Theorem law_mid_one : (112*X k<15*charge k (lx k C))%Z -> (charge k (lx k C)<8*X k+3*Z.of_nat (upperP k)+12)%Z -> exists h Br f,rootLaw n m (S C) h Br (f,3).
Proof.
 intros Lo Hi. assert (Md:lin3xy3_scan.midL true k C) by (apply (lin3xy3_scan.mid_band k C K F (lin3x08_plug.odd_one m));split;assumption).
 assert (Ba:lin3xy3_mid.midAt n m) by (split;[exact (proj1 F)|split;[exact (proj2 F)|split;[exact Md|lia]]]).
 pose proof (lin3xy3_mid.mid_ready_at n m K Ba) as Rd. pose proof (lin3xy3_mid.root_middle n m K HD Ba Room) as Rp. rewrite date2 in Rd,Rp.
 apply (law_one6 n m K (proj1 F) Rd Rp). unfold lin3e772_index.chargeAt in Hi. pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia)). lia.
Qed.
End One.
Section Cover.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (lin3yb1_own.rootC (level n)).
Local Notation m := (lin3yb1_own.rootM (level n)).
Local Notation rootS := lin3yb1_root.rootS.
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
(* any price at most AP at C = 1 mod 4, unpaid: the three new bands *)
Theorem occ_one_law : lin3yb1_root.ROOT_occ_one k -> exists h Br f,rootLaw n m (rootS k) h Br (f,3).
Proof.
 intros (T1 & Np & Cap & Bd). cbv zeta in Bd. assert (K7:7<=k) by lia.
 assert (Es:rootS k=S C) by (unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity]). rewrite Es.
 pose proof (lin3yb1_own.own_over k K7) as Ov. pose proof (lin3yb1_own.own_depth n z Kz K9) as HD. pose proof (lin3yb1_own.own_early n z Kz K9) as Er. pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec.
 assert (Room:forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) by (intros Q H;exact (lin3yb1_own.own_room n z Kz K9 K41 Q (Nat.lt_le_incl _ _ H))).
 change (lin3yb1_root.rootX k) with (lx k C) in Cap,Bd. assert (E1:C=4*m+13) by lia. rewrite E1 in *.
 assert (Late:S (4*m+13)<lin3h92_meter.lastTurnL k) by lia.
 destruct Bd as [(Lo & Hi)|Lo];[exact (law_mid_one n m K7 HD Ov Late Room Lo Hi)|].
 destruct (Z_le_gt_dec (15*charge k (lx k (4*m+13))) (352*X k)) as [W|W].
 - apply (law_wide_one n m K7 HD Ov Late Room);[|exact W]. pose proof (proj1 (lin3yb1_mnum.lx_nums k (4*m+13) K7 Ov ltac:(clear;lia))) as Rg. pose proof (lin3e38_sz.n_A _ Rg) as NA. pose proof (lin3e38_sz.A_big _ Rg) as Bg. lia.
 - destruct (lin3xy3_ladder.law_ladder n m K7 HD Ov Late Room Cap ltac:(lia)) as (h & Br & RL). exists h,Br,lin3f27_link.F1. exact RL.
Qed.
Definition rootGapO (j:nat) : Prop := lin3yb1_root.ROOT_extra j \/ lin3yb1_root.ROOT_miss_odd j \/ lin3yb1_root.ROOT_miss_even j \/ lin3yb1_root.ROOT_occ_three j.
Theorem root_cover_one L : rootS k<=L -> (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (@lin3h15_e504_hist.due true k 0) L 0<=lin3e9_unit.AP (upperP k))%Z ->
 (exists h Br f,rootLaw n m (rootS k) h Br (f,3)) \/ rootGapO k.
Proof.
 intros Late Zero. destruct (lin3yb1_root.root_cover n z Kz K9 K41 L Late Zero) as [RL|G];[left;exact RL|]. unfold lin3yb1_root.rootGap in G. unfold rootGapO.
 destruct G as [G|[G|[G|[G|G]]]];try tauto. left. exact (occ_one_law G).
Qed.
End Cover.

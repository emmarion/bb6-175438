From L3 Require Import e110_to_h08_path e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e246_to_h10_exit e259_to_i38_budget e30_to_e40_chk
 e343_to_e695_law e38_to_e772_index e499_to_e512_hit e697_to_h22_four e732_to_v12_mid e774_to_xf2_cut ex6u_to_xb1_scan ex6u_to_xt1_lroot
 ex6u_to_xt1_lscan ex6u_to_xy2_mid i04_to_w08_occ i42_to_xy3_slot x06_to_xy2_step xw5_to_yb1_own.
(* The line's root cover, k = level N = 1 mod 4, k >= 9, at the level's own root date C = rootC k, m = rootM k, t = rootT k (lin3yb1_own).
   x = rootX k is the price of the root row's marker (C+1)/2 at date C, P = upperP k, X = 4^P, A = 12 P + 16 + 4 x.
   rootS k   : the date the root row starts at: C if the row pays at C (rootFirstL), else C+1.
   root_cover: rootLaw N m (rootS k) h Br (f,3) for some h, Br, f, or rootGap k.  Kinds with a law: ordinary (every t), empty (C even, x <= AP), lean (t = 0, 8 X < x <= 9 X), Low / High at t = 1.
   The others are named: ROOT_extra, ROOT_miss_odd, ROOT_miss_even, ROOT_occ_one, ROOT_occ_three, each a statement about C mod 4 and x; lin3yb1_edgeM.root_any gives all of them a law. *)
From L3 Require lin3e9_unit lin3ya7_roots.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3r_rules lin3e41_tow lin3e221_loop.
Import lin3r_rules lin3e41_tow lin3e221_loop lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Local Opaque lin3h68_root.rootDateL lastTurnL.
Definition rootX (k:nat) : Z := lin3e573_order.valueAt (d0 k) (r0 k) (rootC k) (markerAt 2 (rootC k)).
Definition rootPays (k:nat) : Prop := lin3h68_root.rootFirstL true k (rootC k).
Definition pays_dec k : {rootPays k}+{~rootPays k}.
Proof.
 unfold rootPays,lin3h68_root.rootFirstL. cbv zeta. destruct (Z_le_dec (tollL (dP (d0 k))) (lin3e570_row.rowPrice (d0 k) (r0 k) (rootC k))) as [A|A];[left;left;exact A|].
 destruct (Nat.eq_dec (rootC k mod 2) 1) as [B|B];[|right;tauto]. destruct (Z_lt_dec (AP (dP (d0 k))) (lin3e570_row.rowPrice (d0 k) (r0 k) (rootC k))) as [D|D];[left;right;exact (conj B D)|right;tauto].
Defined.
Definition rootS (k:nat) : nat := if pays_dec k then rootC k else S (rootC k).
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
(* The roots named apart. In all of them the root row does not pay at its date C. *)
Definition ROOT_extra (k:nat) : Prop := rootC k mod 2=1 /\ ~rootPays k /\ (tollL (upperP k)<=rootX k)%Z.
Definition ROOT_miss_odd (k:nat) : Prop := rootC k mod 2=1 /\ ~rootPays k /\ (AP (upperP k)<rootX k<tollL (upperP k))%Z.
Definition ROOT_miss_even (k:nat) : Prop := rootC k mod 2=0 /\ (AP (upperP k)<rootX k<tollL (upperP k))%Z /\ ~(rootT k=0 /\ (8*X k<rootX k<=9*X k)%Z).
Definition ROOT_occ_one (k:nat) : Prop := rootT k=1 /\ ~rootPays k /\ (rootX k<=AP (upperP k))%Z /\
 let A:=lin3e772_index.chargeAt (upperP k) (rootX k) in ((112*X k<15*A /\ A<8*X k+3*Z.of_nat (upperP k)+12) \/ 16*X k<A)%Z.
Definition ROOT_occ_three (k:nat) : Prop := rootT k=3 /\ ~rootPays k /\ (rootX k<=AP (upperP k))%Z.
Definition rootGap (k:nat) : Prop := ROOT_extra k \/ ROOT_miss_odd k \/ ROOT_miss_even k \/ ROOT_occ_one k \/ ROOT_occ_three k.
Section Cover.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation C := (rootC (level n)).
Local Notation m := (rootM (level n)).
Local Notation t := (rootT (level n)).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Lemma start_range : C<=rootS k<=S C. Proof. unfold rootS. destruct (pays_dec k);lia. Qed.
Theorem root_cover L : rootS k<=L -> (lin3e573_order.valueAt (d0 k) (r0 k) L 0<=AP (upperP k))%Z ->
 (exists h Br f,lin3ya7_step.rootLaw n m (rootS k) h Br (f,3)) \/ rootGap k.
Proof.
 intros Late Zero. assert (K7:7<=k) by lia. pose proof (lin3yb1_own.own_over k K7) as Ov. pose proof Ov as (Lim & Over). change (forall q,q<C -> @lin3h17_e546_gate.rootLimit true k q) in Lim. change (~ @lin3h17_e546_gate.rootLimit true k C) in Over.
 pose proof (lin3yb1_own.own_date n z Kz K9) as (Ed & T3). pose proof (lin3yb1_own.own_depth n z Kz K9) as HD. pose proof (lin3yb1_own.own_early n z Kz K9) as Er.
 assert (Room:forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) by (intros Q H;exact (lin3yb1_own.own_room n z Kz K9 K41 Q (Nat.lt_le_incl _ _ H))).
 pose proof (lin3yb1_own.own_eq n z Kz K9) as Ec.
 unfold rootS in *. destruct (pays_dec k) as [Py|Np].
 { left. do 3 eexists. rewrite Ed in Lim,Over,Room,Late |- *. pose proof Py as Py'. unfold rootPays in Py'. rewrite Ed in Py',Er.
   assert (Lt:lin3x03_mid.cutDate m t<lastTurnL k) by (clear - Er;lia).
   exact (lin3ya7_roots.law_ordinary n m t L T3 K7 HD (conj Lim (conj Over (conj Py' Lt))) Room Late Zero). }
 destruct (Nat.eq_dec (C mod 2) 0) as [Ev|Od].
 - (* even date *)
   assert (T02:t=0 \/ t=2). { pose proof (Nat.div_mod_eq C 2). lia. }
   assert (Mk:markerAt 2 C=C/2) by exact (proj1 (lin3x10_root.half_even C Ev)).
   assert (Bl:(rootX k<tollL (upperP k))%Z).
   { unfold rootX. rewrite Mk. apply Z.nle_gt. intro H. apply Np. left. exact H. }
   destruct (Z_le_gt_dec (rootX k) (AP (upperP k))) as [XA|XA].
   { left. do 3 eexists. assert (Em:lin3x31_empty.emptyRootAt n m t).
     { unfold lin3x31_empty.emptyRootAt. rewrite <-Ed. split;[exact Lim|]. split;[exact Over|]. split;[exact (conj Ev XA)|lia]. }
     rewrite Ed in Room |- *. exact (lin3ya7_roots.law_empty n m t K7 HD T02 Em Room). }
   destruct T02 as [T0|T2].
   + destruct (Z_lt_dec (8*X k) (rootX k)) as [L8|L8];[|right;right;right;left;split;[exact Ev|split;[(clear - Bl XA;lia)|(clear - L8;lia)]]].
     destruct (Z_le_gt_dec (rootX k) (9*X k)) as [L9|L9];[|right;right;right;left;split;[exact Ev|split;[lia|lia]]].
     left. assert (E0:C=4*m+12) by lia. unfold rootX in L8,L9,XA,Bl. rewrite E0 in *.
     destruct (lin3ya7_roots.law_lean n m K7 HD) as (Br & RL).
     * split;[exact Lim|]. split;[exact Over|]. split;[|lia]. unfold lin3x10_root.leanAtRoot. cbv zeta. lia.
     * lia.
     * exact Room.
     * do 3 eexists. exact RL.
   + right;right;right;left. split;[exact Ev|]. split;[lia|lia].
 - assert (O:C mod 2=1) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (tollL (upperP k)) (rootX k)) as [Tl|Tl];[right;left;exact (conj O (conj Np Tl))|].
   destruct (Z_le_gt_dec (rootX k) (AP (upperP k))) as [XA|XA];[|right;right;left;split;[exact O|split;[exact Np|lia]]].
   assert (T13:t=1 \/ t=3). { pose proof (Nat.div_mod_eq C 2). lia. }
   destruct T13 as [T1|T1];[|right;do 4 right;exact (conj T1 (conj Np XA))].
   set (A:=lin3e772_index.chargeAt (upperP k) (rootX k)).
   assert (Dc:(15*A<=112*X k \/ 8*X k+3*Z.of_nat (upperP k)+12<=A<=16*X k)%Z \/ ((112*X k<15*A /\ A<8*X k+3*Z.of_nat (upperP k)+12) \/ 16*X k<A)%Z) by lia.
   destruct Dc as [Bd|G];[|right;do 3 right;left;exact (conj T1 (conj Np (conj XA G)))].
   left. assert (E1:C=4*m+13) by lia. assert (Pn:(0<=X k)%Z) by (apply Z.pow_nonneg;lia).
   assert (X4:(rootX k<=4*X k)%Z) by (unfold A,lin3e772_index.chargeAt in Bd;lia).
   destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V _].
   assert (N0:(0<=rootX k)%Z).
   { unfold rootX. pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V (lin3w08_occ.marker_half C)) as F. pose proof (proj1 V) as (_ & _ & _ & LO & _). lia. }
   assert (Rt:lin3e773_lower.retryPrice (d0 k) (rootX k)) by (split;[exact N0|unfold lin3e773_lower.retryBand;cbv zeta;change (dP (d0 k)) with (upperP k);fold A;clear - Bd Pn;lia]).
   unfold rootX in Rt,X4. rewrite E1 in *.
   assert (Ba:lin3xt1_lroot.bandAt n m). { split;[exact Lim|]. split;[exact Over|]. split;[exact (conj (lin3x08_plug.odd_one m) Rt)|lia]. }
   assert (ED:lin3x03_mid.cutDate m 2=S (4*m+13)) by (unfold lin3x03_mid.cutDate;lia).
   pose proof (lin3xt1_lroot.band_ready_at n m K7 Ba) as Rd. pose proof (lin3xt1_lroot.root_band n m K7 HD Ba Room) as Rp. rewrite ED in Rd,Rp.
   destruct (lin3xy3_slot.line_slot n m K7 Lim ltac:(clear - X4 Pn;unfold X in *;lia)) as (Sl & Fr).
   do 3 eexists. exact (lin3ya7_roots.law_second n m _ _ K7 Rd Rp Sl Fr X4).
Qed.
End Cover.

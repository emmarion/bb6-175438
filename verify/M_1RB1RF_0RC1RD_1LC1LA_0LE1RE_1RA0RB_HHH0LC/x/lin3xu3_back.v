From Coq Require Import Lia ZArith.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e105_skel lin3e111_marg lin3e525_tick lin3e714_reserve lin3e714_train lin3e93_sweep lin3f10_guard lin3f27_link lin3e223_place lin3e257_measured lin3e259_index lin3e671_law lin3e786_switch lin3e774_residue lin3e772_index.
From L3 Require lin3exk_law lin3xe4_head lin3xu3_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma value_zero d r C : lin3e41_tow.LvD d -> lin3e573_order.valueAt d r C 0=lin3e570_row.rowIn d r C.
Proof. intro D. unfold lin3e573_order.valueAt,lin3e530_ledger.passAt. rewrite lin3e567_order.marker_zero by exact (proj1 (proj2 D)). reflexivity. Qed.
Local Opaque p4 BQ lin3e671_law.rootDate lin3e573_order.valueAt lin3e504_hist.due.
Local Notation contact := lin3x05_guard.contact.
Local Notation shortToken := lin3e775_walk.shortToken.
Local Notation shortCost := lin3e775_walk.shortCost.
(* lin3xu3_back: the reading stated on the tape form lin3e775_slot.shortBack, and at the root row. *)
(* The price side: everything the reading needs about x.  stopAt is the outcome of priceSeek. *)
Definition backP P (x:Z) : Prop :=
 lin3e38_sz.RegSz P /\ lin3e39_sz.ChSz P /\ P mod 4=0 /\ (x mod 4=3 /\ 0<=x /\ 352*scale P<15*chargeAt P x)%Z /\ lin3e777_child.switchBand P x /\
 (let '(n,T,v):=lin3e775_law.priceSeek P x in lin3xu3_num.stopAt P n T).
(* a fee that holds the frozen child word with room to spare: true of every fee without an older word behind it *)
Definition fullFee P (g:N) : Prop := (446*(scale P*scale P)<=Z.of_N g<=64*p4 (Pnx P))%Z /\ rN g=3.
Theorem back_alone x0 mg P x g q s : x0<=1 -> backP P x -> fullFee P g -> rOK mg -> rOK (mg+1) -> Pnx P+36<=q -> q+4*P+13<=limit P ->
 lin3xu3_core.frontX x0 mg P q s ->
 exists obj len e,lin3xu3_core.StepX x0 s obj len e /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (q+2*P+6+x0) 3 e /\
  forall T,den (lin3e775_slot.shortBack P x g T) 0inf=obj (den T 0inf).
Proof.
 intros X01 (R & Ch & M4 & (X3 & X0 & Lo) & Hi & St) ((Fl & Fu) & Fr) R0 R1 Q Lim F.
 unfold lin3e775_slot.shortBack. destruct (lin3e775_law.priceSeek P x) as [[n T] v] eqn:Sk.
 destruct (lin3xu3_num.back_marks P x n T v R Ch M4 X3 X0 Lo Hi Sk St) as (Mk & Cb & C4 & _).
 pose proof (lin3xu3_num.rest_ok P g _ R Ch M4 Fl Fu Fr Cb C4) as Rs.
 exact (lin3xu3_core.read_child x0 mg P _ _ _ 3 q s X01 ltac:(pose proof (proj1 R);lia) R0 R1 Mk Rs Q Lim F).
Qed.
(* the older word behind, gap g1 = rest of the fee large enough (15 A / X up to about 400) *)
Theorem back_older x0 mg P x g gf q s : x0<=1 -> backP P x -> rOK mg -> rOK (mg+1) -> Pnx P+36<=q -> q+4*P+13<=limit P ->
 (let '(n,T,v):=lin3e775_law.priceSeek P x in lin3xu3_num.restOK P (Z.to_N (Z.of_N g-4-shortCost (P+(P-n)) n T)) 1) ->
 lin3e723_intro.priceB P gf -> lin3e723_intro.residueB P gf=3 ->
 lin3xu3_core.frontX x0 mg P q s ->
 exists obj len e,lin3xu3_core.StepX x0 s obj len e /\ margin (mg+1) (p4 (Pnx P)) KV x0 (q+4*P+13) 3 e /\
  forall T,den (lin3e775_slot.shortBack P x g (runsB P (Some gf) T)) 0inf=obj (den T 0inf).
Proof.
 intros X01 (R & Ch & M4 & (X3 & X0 & Lo) & Hi & St) R0 R1 Q Lim Rs Pb Rb F.
 unfold lin3e775_slot.shortBack. destruct (lin3e775_law.priceSeek P x) as [[n T] v] eqn:Sk.
 destruct (lin3xu3_num.back_marks P x n T v R Ch M4 X3 X0 Lo Hi Sk St) as (Mk & _).
 exact (lin3xu3_core.read_older x0 mg P _ _ _ gf q s X01 ltac:(pose proof (proj1 R);lia) M4 Ch R0 R1 Mk Rs Pb Rb Q Lim F).
Qed.
Section Root.
Variable k : nat.
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis K : 7<=k.
Hypothesis Odd : C mod 2=1.
Hypothesis Sh : lin3exk_law.shorted k.
(* the search stops soundly at the root for the whole band: the digits of the root contact, read through lin3xd0_row.cross_short at a slot chosen to fit *)
Lemma root_stop : let '(n,T,v):=lin3e775_law.priceSeek P (contact k) in lin3xu3_num.stopAt P n T.
Proof.
 pose proof (root_date k K) as F. destruct Sh as (Lo & Hi).
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e777_slot.switch_limit P (contact k) Rg Hi) as Cap.
 destruct (lin3exk_root.short_scan k C K F Odd Cap) as (Scan & LP & _). cbv zeta in Scan,LP.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (rs:=lin3e594_prefix.saved d r C (markerAt 2 C)) in *. set (a:=lin3e570_row.rowIn d r C) in *.
 destruct (lin3e669_origin.bottom_ready k K) as [V _]. fold d r in V.
 pose proof (lin3e669_align.floor_value d r C 0 V ltac:(lia)) as A0. rewrite (value_zero d r C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xd0_row.cross_short d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by lia;lia)) as (Bs & u & b & _ & E0 & CD & _).
 change (lin3e41_tow.dP d) with P in CD,E0,LP. rewrite LP in CD.
 change (lin3e573_order.valueAt d r C (markerAt 2 C)) with (contact k) in CD.
 pose proof (lin3xe3_root.root_residue k C K F Odd) as Res.
 pose proof (lin3exk_contact.root_drop k (contact k) u b _ ltac:(lia) Res E0 Lo CD) as Z. change (lin3e38_lvl.PL k 1) with P in Z.
 destruct (lin3e775_law.priceSeek P (contact k)) as [[n T] v]. exact (lin3xu3_num.stop_any P _ _ n T v Lo Hi (proj1 Z)).
Qed.
Lemma root_back : backP P (contact k).
Proof.
 pose proof (root_date k K) as F. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA.
 destruct (lin3e669_origin.bottom_ready k K) as [V _].
 pose proof (lin3e669_align.floor_value _ _ C (markerAt 2 C) V ltac:(unfold markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia)) as A0.
 change (lin3e38_fin.lo2K k<=contact k)%Z in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2). unfold upperP,Pnx. lia. }
 split;[|split;[exact (proj2 Sh)|exact root_stop]]. split;[|split;[lia|exact (proj1 Sh)]].
 pose proof (lin3xe3_root.root_residue k C K F Odd) as Res. change (contact k mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k)%Z in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (contact k) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=(4*e)%Z) by (exists (4^Z.of_nat (k+5))%Z;unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (contact k mod (4*e))%Z (contact k/(4*e))%Z. clear. intros. lia.
Qed.
(* the root's fee at a date 1 mod 4 (no older word) *)
Lemma root_fee : C mod 4=1 -> exists g,lin3e720_land.slots k C=(markerAt 2 C,sixGap P,Some g,None) /\ fullFee P g.
Proof.
 intro M. pose proof (root_date k K) as F. pose proof (lin3x05_one.root_large k K) as L12.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with P in Rg.
 destruct (lin3x05_slot.slots_step k C K F L12 M) as (G & a & Rich & A & S1 & _).
 pose proof (lin3v10_slot.root_slots_one k C K F L12 M) as (G1 & G2). rewrite S1 in G1,G2.
 cbn [lin3i42_link.botOKG lin3i42_link.botG fst snd] in G1,G2. destruct G1 as (_ & _ & _ & Fe). injection G2 as Re.
 eexists. split;[exact S1|]. pose proof (lin3xu3_num.hold_big P G a Rg Rich A) as B.
 split;[split;[|exact (proj2 Fe)]|exact Re]. pose proof (scale_pos P). change (upperP k) with P in *. nia.
Qed.
(* the reading of the root rear of lin3exk_root.root_short at C = 1 mod 4, for either register *)
Theorem root_one x0 mg U y e : x0<=1 -> C mod 4=1 -> rOK mg -> rOK (mg+1) -> Pnx P+36<=y -> y+4*P+13<=limit P -> lin3xu3_core.frontX x0 mg P y e ->
 exists obj len e',lin3xu3_core.StepX x0 e obj len e' /\ margin (mg+1) (p4 (Pnx P)) K1 (1-x0) (y+2*P+6+x0) 3 e' /\
  den (lin3exk_root.shortBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros X01 M R0 R1 Y Lim F. destruct (root_fee M) as (g & S1 & Fe).
 destruct (back_alone x0 mg P (contact k) g y e X01 root_back Fe R0 R1 Y Lim F) as (obj & len & e' & Run & Mg & D).
 exists obj,len,e'. split;[exact Run|]. split;[exact Mg|]. unfold lin3exk_root.shortBottom. rewrite S1. exact (D _).
Qed.
End Root.
(* the child's premise bottomLaw of lin3xe4_head.child_step_genM *)
Theorem child_bottom k : 7<=k -> rootDate k mod 4=1 -> lin3exk_law.shorted k -> lin3xe4_head.bottomLaw (lin3exk_root.shortBottom k) k (6*upperP k+18).
Proof.
 intros K M Sh U y e Y Lim F.
 assert (O:rootDate k mod 2=1).
 { pose proof (Nat.div_mod (rootDate k) 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(rootDate k/4)));lia. }
 destruct (root_one k K O Sh 0 19 U y e ltac:(lia) M ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Y ltac:(lia) (or_introl F)) as (obj & len & e' & Run & Mg & D).
 exists obj,len,e',(y+2*upperP k+6). split;[exact Run|]. split.
 - unfold frontAt. cbn [fK fH]. replace (y+2*upperP k+6) with (y+2*upperP k+6+0) by lia. exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (p4_nonneg _) Mg).
 - split;[lia|exact D].
Qed.
(* the root before the contact is paid: premise lin3xe4_stop.early *)
Theorem early_short k : 7<=k -> rootDate k mod 2=1 -> lin3exk_law.shorted k -> lin3xe4_stop.early k.
Proof.
 intros K O (Lo & Hi). unfold lin3xe4_stop.early.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with (upperP k) in Rg.
 pose proof (lin3e777_slot.switch_limit (upperP k) (contact k) Rg Hi) as Cap.
 destruct (lin3e669_origin.bottom_ready k K) as [(D & _ & Cp & _) _].
 refine (Z.le_trans _ _ _ (lin3e573_order.mark_order _ _ (rootDate k) (rootDate k/2) (rootDate k) (markerAt 2 (rootDate k)) D Cp _ _ (le_n _) _) Cap).
 - apply Nat.Div0.div_le_upper_bound. lia.
 - unfold markerAt. pose proof (Nat.Div0.mul_div_le (rootDate k+1) 2). lia.
 - unfold markerAt. apply Nat.Div0.div_le_mono. lia.
Qed.

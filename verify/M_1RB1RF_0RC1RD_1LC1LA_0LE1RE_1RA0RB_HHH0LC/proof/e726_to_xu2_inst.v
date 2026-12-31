(* 6 former files, each a module of its old name. *)
From L3 Require Import landing e270_land_to_land e235_to_x75_room b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e12_to_e12_place d25_to_e24_law_p1
 d25_to_s5_absorb e108_to_xv8_fall e15_to_e17_bval e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e311_to_e525_entry e318_to_i23_rows e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_w48_pow
 e40_to_e273_merge e415_to_e415_join e445_to_i49_final e495_to_e498_short e53_to_e231_rear e573_to_e601_four e702_to_xd9_head e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e83_to_e105_model e89_to_e701_range e9_to_e16_pi exv_to_exv_law r2_to_r6_sym r_to_t_count.
From L3 Require lin3b1_jump lin3e17_ret lin3e24_end lin3e27_geo lin3e35_kap lin3e8_arith lin3e93_sweep lin3e9_inv lin3i04_start lin3k_phi lin3r_round
 lin3r_rules lin3s7_blk.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3w11_rows.
Import lin3e27_geo lin3e39_inst lin3e555_order lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque lamT kapT.
Lemma gain_nn l u i : 2<=l -> 0<=gainAt l u i.
Proof. intro L. unfold gainAt. apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. Qed.
Lemma size_pow n : (N.to_nat 976<=n)%nat -> 65536*(Z.of_nat n+2)<4^Z.of_nat n.
Proof.
 intro N. induction N as [|n N IH];[vm_compute;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma half_le u : (u/2<=u)%nat. Proof. apply Nat.div_le_upper_bound;lia. Qed.
End lin3w11_rows.

Module lin3w13_rootg.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e83_law lin3e223_place lin3e9_unit lin3h17_e546_gate lin3e309_factors lin3e92_inv lin3e38_fin.
Lemma reg_row k : (4<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (regPL k 1 ltac:(lia)). Qed.
Lemma yq_pos k : (4<=k)%nat -> 0<Yq k 12 3.
Proof. intro K. apply lin3e92_inv.Yq_pos;first [exact K|unfold expOK;lia|lia]. Qed.
Import lin3e227_upper.
(* Put the price ceiling, AP and the toll in one unit of account.
   The last two implications express the reserve needed at level four
   and the maximum excess allowed on a full crossing. *)
Record thresholds k : Prop := {
 limit_nn : 0<=limitMass k;
 limit_high : 4*limitMass k<=lam2*root_power k;
 ap_band : 30*limitMass k<=vL lam2 (kap2K k) (AP (upperP k))<8*lam2*root_power k;
 toll_mass : 3*vL lam2 (kap2K k) (tollL (upperP k))<32*lam2*root_power k;
 toll_room : forall x,vL lam2 (kap2K k) x<=41*limitMass k ->
    root_power k<=4*(tollL (upperP k)-x);
 fee_room : forall x,vL lam2 (kap2K k) x<=256*limitMass k ->
    x-tollL (upperP k)<=64*root_power k
}.
Lemma root_bounds k : (4<=k)%nat -> thresholds k.
Proof.
 intro K. pose proof (reg_row k K) as R.
 pose proof (proj1 (lin3e547_bounds.ceiling_bounds k ltac:(lia))) as N.
 pose proof (lin3h78_wide.ap_form _ R) as A. pose proof (lin3h78_wide.toll_form _ R) as T.
 pose proof (lin3e547_bounds.tiny_pad (upperP k) ltac:(unfold RegSz in R;lia)) as B.
 constructor;unfold limitMass,root_power,vL,lam2,M2K in *;fold (upperP k) in *;intros;lia.
Qed.
End lin3w13_rootg.

Module lin3exv_rows.
(* The next row's marker 0 is about four times the value, for every level k and row j.  Coordinates: j = row - 2, the root row is root k.
   four_exact: the exact identity on masses.  At t: the row at date 4t, marker 2t (its price at a date 0 mod 4);
   the next row at date t-3, marker 0. *)
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e555_order lin3exv_law.
Local Opaque lamT.
Lemma lam_S i : lamT (S i)=mm (lamT i)*mm (lamT i). Proof. exact (next_square (lamT i)). Qed.
Lemma size_S k i : 4^Z.of_nat (PL k (S i))=65536*(4^Z.of_nat (PL k i))^4.
Proof. exact (lin3e305_transfer.quartic_size (PL k i)). Qed.
(* The first call of a row carries three plain factors. The exponents
   then match at every later call. *)
Theorem four_exact P l V t : (3<=t)%nat ->
 mm l^3*(gainAt (lamNext l) (t-3) 0*(lin3e302_pure.factor P l*(muL l*(l^3*V))))=
 Sp l*Gr l (4^Z.of_nat P)*(gainAt l (4*t) (2*t)*V).
Proof.
 intro T. unfold gainAt,mm,lamNext. rewrite Nat.sub_0_r,lin3e302_positive.factor_product.
 change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,<-Z.pow_mul_r by lia.
 rewrite (Z.pow_mul_l l (muL l) (2*Z.of_nat (t-3))).
 replace (Z.of_nat (2*t)) with (2*Z.of_nat (t-3)+6) by lia.
 replace (Z.of_nat (4*t-2*t)) with (2*Z.of_nat (t-3)+3+3) by lia.
 rewrite !Z.pow_add_r by lia. ring.
Qed.
End lin3exv_rows.

Module lin3w23_marker.
Import lin3e27_geo lin3e83_law lin3e255_tick lin3e555_order lin3e699_guard lin3e573_order lin3e38_k2 lin3e223_place lin3e227_upper lin3e9_unit lin3e93_sweep lin3h68_root lin3h17_e546_gate lin3e309_factors lin3i04_start lin3w13_rootg.
Local Opaque valueAt lin3h17_e546_gate.startMass base_power limitMass seedFactor N1 N2.
(* In the bound the start enters only through its factor, 1 or 16,336. *)
Lemma root_cap b k u j m : (4<=k)%nat -> (j<=u)%nat -> 0<=m ->
 gainAt lam2 u j*Yq k 12 3*N1<=m*seedFactor b*(N2*base_power k) ->
 capital (root k) (valueAt (root k) (lin3e636_base.before b k) u j)<=m*limitMass k.
Proof.
 intros K J M H. pose proof (factor_range b) as F.
 pose proof (sharp_limit k _ (m*seedFactor b) K (lin3w11_rows.gain_nn lam2 u j ltac:(unfold lam2;lia)) ltac:(unfold lam2;nia) H) as A.
 rewrite (mass_scale b k ltac:(lia)),lin3root_row.opening_mass in A.
 rewrite (mass_mark _ _ u j (lin3e255_tick.root_ok k ltac:(lia)) J).
 change (gainAt lam2 u j*capital (root k) (lin3e636_base.before b k)<=m*limitMass k).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (seedFactor b) ltac:(lia))). clear - A. lia.
Qed.
(* Marker zero at the date q+1 has the gain lam2^(q+1), and the first
   amount of the turn q has one more factor. *)
Lemma marker_mass b k q m t : (4<=k)%nat -> 0<=m ->
 N1<=m*N2*(t*lam2) -> t*firstAmount b k q<=2^pK k ->
 capital (root k) (valueAt (root k) (lin3e636_base.before b k) (S q) 0)<=m*limitMass k.
Proof.
 intros K M Check Paid. pose proof (factor_range b) as F.
 assert (H:t*firstAmount false k q<=seedFactor b*2^pK k) by (rewrite (first_scale b);nia).
 apply root_cap;[exact K|lia|exact M|].
 set (Y:=gainAt lam2 (S q) 0*Yq k 12 3). assert (E:lam2*Y=firstAmount false k q).
 { change (firstAmount false k q) with (Yq k 12 3*lam2^Z.of_nat (q+2)). unfold Y,gainAt. rewrite Nat.sub_0_r. replace (q+2)%nat with (S (S q)) by lia.
   rewrite (Nat2Z.inj_succ (S q)),Z.pow_succ_r by lia.
   change (muL lam2^Z.of_nat 0) with 1. ring. }
 assert (Y0:0<=Y).
 { apply Z.mul_nonneg_nonneg;[apply lin3w11_rows.gain_nn;unfold lam2;lia|pose proof (yq_pos k K);lia]. }
 rewrite <-E in H. change (base_power k) with (2^pK k).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ Y0 Check) as C.
 assert (P:0<=m*N2) by (apply Z.mul_nonneg_nonneg;[lia|vm_compute;discriminate]).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ P H) as B. clear - B C. lia.
Qed.
Lemma kept b k q : (4<=k)%nat -> turnPaid b k q=true ->
 valueAt (root k) (lin3e636_base.before b k) (S q) 0<=AP (upperP k).
Proof.
 intros K H. apply Z.ltb_lt in H.
 pose proof (marker_mass b k q 30 (160*1021*256*1021) K ltac:(lia) ltac:(vm_compute;discriminate) (Z.lt_le_incl _ _ H)) as M.
 pose proof (proj1 (ap_band _ (root_bounds k K))) as L. change (capital (root k)) with (vL lam2 (kap2K k)) in M. unfold vL,lam2 in M,L. lia.
Qed.
Lemma fee_cap b k q : (4<=k)%nat -> 5*1021*256*1021*firstAmount b k q<=2^pK k ->
 valueAt (root k) (lin3e636_base.before b k) (S q) 0-tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K H. pose proof (marker_mass b k q 256 (5*1021*256*1021) K ltac:(lia) ltac:(vm_compute;discriminate) H) as M.
 rewrite p4_eq. exact (fee_room k (root_bounds k K) _ M).
Qed.
End lin3w23_marker.

Module lin3xu2_enter.
(* how a climber with price x > AP P comes to `highSlot`: it drops the marker of the last saved gap, the fresh register of size P stands
   in front of the slot marker with x cells left, drops the six-gap marker 6 LpN P + 2, and crosses the slot marker with size P - 1. The contact is that of size K = P - 1, for any price that lands there. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_law lin3e24_end lin3e24_law
 lin3e108_end lin3e35_kap lin3e35_cst lin3e38_sz lin3e772_index lin3e774_residue lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3xu2_core.
Local Opaque KR.
(* the climber in front of the last saved marker: price x = what is left of the gap *)
Theorem enter_high P s n G x :
 RegSz P -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x -> 0<=UKg (P-1)-UKg P+x -> meets (P-1) (sixGap P) (Z.to_N (UKg (P-1)-UKg P+x)) ->
 exists a b G',highSlot P x a b G' /\
 forall l rr,cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (dts P) rr) -[tm]->*
  pos (P-1) a b G' P (ls l (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N])) rr.
Proof.
 intros Rg Hs Ex R0 Land. pose proof (proj1 Rg) as Big.
 set (K:=(P-1)%nat) in *. assert (EP:P=S K) by (unfold K;lia).
 pose proof (UK_R P Rg) as UC. change (UKg P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) in UC.
 pose proof (UKg_gen K ltac:(lia)) as UK0. change (lin3e9_inv.kap K) with (kapG 3 K) in UK0.
 pose proof (KR_UKg K ltac:(lia)) as KK. pose proof (KR_R P Rg) as KP.
 pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
 pose proof (kapG_le 3 K) as K3. pose proof (LpN_lin P) as Lin.
 assert (Six:Z.of_N (sixGap P)=6*Z.of_N (LpN P)) by (unfold sixGap;lia).
 set (G1:=(G-bOf (S P) s)%N). assert (EG:Z.of_N G1=x) by (unfold G1;lia).
 destruct (fresh_gap K G1 (UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) ltac:(lia)) as [Hb Er]. rewrite <-EP in Hb,Er.
 destruct (meets_from K _ _ (freshN P) 2 G1 ltac:(lia) Land ltac:(rewrite <-EP;exact (fresh_le P)) ltac:(rewrite <-EP;lia)) as (a & b & G' & (A1 & A2 & A4 & A3) & Go).
 rewrite Z2N.id in A3,A4 by exact R0. rewrite <-EP in A1,A4,Go.
 assert (EA:lowAim K a G'=lowStart P x+2*scale (S P)).
 { unfold lowAim,lowStart,chargeAt. rewrite (low_correction K ltac:(lia)),<-EP,(scaleS P). lia. }
 exists a,b,G'. split.
 - unfold highSlot. fold K. split;[lia|]. split;[exact A1|]. split;[unfold lowStart,chargeAt;rewrite (scaleS P);lia|]. split;[exact EA|unfold label;lia].
 - intros l rr.
   eapply evstep_trans;[exact (lin3e12_place.level_run P t1 s G l (N.to_nat n) _ ltac:(lia) (or_intror eq_refl) Hs ltac:(lia))|]. fold G1.
   specialize (Go (ls l [2;6+3*N.to_nat s+N.to_nat n]%nat) (trainR (dts P) rr)). pose proof (fresh_block P) as FB.
   replace (6+3*N.to_nat (freshN P)+N.to_nat 2)%nat with (N.to_nat (N.of_nat (6*Lp P+2))) in Go by lia.
   unfold pos. rewrite <-EP. change (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N]) with ([2;N.to_nat (N.of_nat (6*Lp P+2))]++btoks [(6+3*s+n)%N])%nat.
   rewrite lin3w_wipe.ls_append. cbn [btoks flat_map app]. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
   replace (N.to_nat (freshN P)) with (2*Lp P-2)%nat in Go by lia. exact Go.
Qed.
End lin3xu2_enter.

Module lin3xu2_row.
(* The cascade as a visit of a row.  Any regular size P with its digit count h and lowest price lo, any list rs, no route, no level, no table; the residue only through `apart`.
   strip_turn   strip j, from the contact inside the slot marker (lin3e525_tick.shortScan) or, on a positive strip, past it (last landing at size P - 1, as in the lean law);
   train_turn   15A > 512 X: the register falls as a whole train of size q (the lean law's tape at i = 0). *)
(* the markers a visit leaves, first dropped first, then its token *)
Import lin3e276_trail lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e8_arith lin3e9_ret
 lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e525_tick lin3e40_cross lin3e38_sz lin3e223_place
 lin3e280_gap lin3e774_residue lin3e108_end lin3e772_index lin3e775_seed lin3e775_base lin3e775_bill lin3e775_walk lin3xu2_seed lin3xu2_fall
 lin3xu2_core lin3xu2_enter.
Definition dropped (ms:list Z) (tok:Z) := map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)].
Definition shortTape g R q n T := sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R.
(* The fall down strip j. From the far contact, behind the six-gap marker, that marker is the first label. *)
Definition stripFall (far:bool) P j x := if far then let '(ws,e):=cascadeH P (Nat.pred j) x in (sixLabel P::ws,e) else cascade P j x.
Definition stripBack far P j x g R := let '(ws,(q,n,T,v)):=stripFall far P j x in trailRuns (dropped (ws++[v]) (shortToken n T)) (shortTape g R q n T).
Definition leanBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2))) (placeTape q n T g R).

(* a paid contact v at size P: it lands and the marker behind it is long.  Asked of every contact but the last: the last, x, is past the last landing of size P
   (x > AP P), so asking it there would make the premise empty; it lands at size P - 1 instead. *)
Definition paidAt P lo v := lo<=v<=AP P /\ Lands P v.
Definition highScan P lo r rs := let x:=lastPaid P r rs in
 RegSz P /\ (forall v,lo<=v<=AP P -> 32*Z.of_nat P+30<=KR P+4-3*v) /\
 Forall (fun v=>lo<=v<=AP P) rs /\ Forall (paidAt P lo) (removelast (newL P r rs)) /\
 0<=x /\ Lands (P-1) (UKg (P-1)-UKg P+x).
Lemma enter_row P lo r rs s n Y :
 let x:=lastPaid P r rs in
 highScan P lo r rs -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b G,ge2 Bs /\ left_labels P rs r s n Bs /\ highSlot P x a b G /\
 forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (dts P) t)) -[tm]->*
  pos (P-1) a b G P (ls l (btoks (leftOf [sixLabel P]++Bs))) t.
Proof.
 intros x (Reg & Gap & Rs & Paid & X0 & Land) S0 Er. fold x in X0,Land.
 pose proof (proj1 Reg) as HP. pose proof (proj1 Land) as R0.
 destruct (lin3e675_drop.walked_cross P r rs (conj (Forall_impl _ Gap Rs) (Forall_impl _ (fun v H=>proj2 H) Paid))) as [V Q].
 assert (Xl:rAt (KR P) r (map gz (gapsOf P rs))=x) by (rewrite <-trR_last,Q;reflexivity).
 rewrite <-Er in V.
 destruct (crossU_run P ltac:(lia) (gapsOf P rs) s n Y S0 V) as (Bs & s1 & n1 & G0 & (Ge & Hs1 & Cross) & _ & Last & Lab).
 rewrite Er in Last,Lab. rewrite Xl in Last. rewrite Q in Lab.
 destruct (enter_high P s1 n1 G0 x Reg Hs1 Last ltac:(lia)
   ltac:(pose proof (six_wide P ltac:(lia));apply landing;[lia|rewrite Z2N.id by lia;exact Land|unfold sixGap;lia])) as (a & b & G & Slot & Go).
 exists ((6+3*s1+n1)%N::Bs),a,b,G. split;[constructor;[lia|exact Ge]|]. split.
 - unfold left_labels. cbn [rev]. rewrite map_app. cbn [map]. rewrite Lab. f_equal. rewrite (KR_KU P ltac:(lia)). reflexivity.
 - split;[exact Slot|]. intros l t. rewrite trailR_app,trailR_one. unfold lin3e230_enter.upAt.
   eapply evstep_trans;[apply Cross|].
   replace (leftOf [sixLabel P]) with [N.of_nat (6*Lp P+2)] by
     (unfold leftOf,sixLabel;rewrite LpN_eq;cbn [app map rev];f_equal;lia).
   change (N.of_nat (6*Lp P+2)::(6+3*s1+n1)%N::Bs) with ([N.of_nat (6*Lp P+2);(6+3*s1+n1)%N]++Bs). rewrite btoks_app,lin3w_wipe.ls_append. apply Go.
Qed.
Definition rowScan (far:bool) P lo r rs := if far then highScan P lo r rs else shortScan P lo r rs.
Definition contactOf (far:bool) P x := if far then exists a b G,highSlot P x a b G else exists G a b,lin3e27_merge.contactData P x G a b.
(* Instantiating a scan at zero reads the slot without consuming it. *)
Lemma scan_contact far P lo r rs : rowScan far P lo r rs -> 0<=r+Z.of_N (bOf (S P) 0) -> contactOf far P (lastPaid P r rs).
Proof.
 intros Scan R0. pose proof (Z2N.id _ R0) as E. destruct far;cbn [rowScan contactOf] in *.
 - destruct (enter_row P lo r rs 0%N 0%N (Z.to_N (r+Z.of_N (bOf (S P) 0))) Scan (N.le_0_l _) ltac:(lia)) as (_ & a & b & G & _ & _ & Slot & _).
   exists a,b,G. exact Slot.
 - destruct (cross_short P lo r rs 0%N 0%N (Z.to_N (r+Z.of_N (bOf (S P) 0))) Scan (N.le_0_l _) ltac:(lia)) as (_ & a & b & G & _ & Slot & _).
   exists G,a,b. exact Slot.
Qed.
(* The one entrance of a fall, for both contacts: the markers of the row and those of the fall lie on the left, and the
   register is fresh at its last size, in front of what follows the slot marker. *)
Lemma enter_fall far P h lo r rs j : let x:=lastPaid P r rs in
 rowScan far P lo r rs -> (far=true -> (1<=j)%nat) -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> 15*(lowStart P x+raise P j)<8*scale P ->
 forall s n Y,(s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 let '(ws,(q,u,T,v)):=stripFall far P j x in
 fallsTo P j x ws q u T v /\ lin3xu2_seek.halted P h (lowStart P x+raise P j) (P-j) u T v /\
 exists Bs,ge2 Bs /\ left_labels P rs r s n Bs /\
  forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (dts P) t)) -[tm]->* freshAt q u T v (ls l (btoks (leftOf ws++Bs))) t.
Proof.
 intros x Scan J1 H2 Lg W Top s n Y Sn B. destruct far;cbn [rowScan stripFall] in *.
 - destruct j as [|i];[specialize (J1 eq_refl);lia|]. cbn [Nat.pred].
   destruct (enter_row P lo r rs s n Y Scan Sn B) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
   pose proof (lin3xu9_cast.visitHG P h x a b G i H2 Lg W Slot Top) as V.
   destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Fall & St & _ & Run) _].
   split;[exact Fall|]. split;[exact St|]. exists Bs. split;[exact Ge|]. split;[exact Labels|]. intros l t.
   change (sixLabel P::ws) with ([sixLabel P]++ws). unfold leftOf. rewrite map_app,rev_app_distr,<-app_assoc,btoks_app,lin3w_wipe.ls_append.
   exact (evstep_trans _ _ _ _ (Cross l t) (Run _ t)).
 - destruct (cross_short P lo r rs s n Y Scan Sn B) as (Bs & a & b & G & (Ge & _ & Cross) & CD & Labels).
   pose proof (lin3xu9_cast.visitBG P h x a b G j (proj1 Scan) H2 Lg W CD Top) as V.
   destruct (cascade P j x) as [ws [[[q u] T] v]]. destruct V as [(Fall & St & _ & Run) _].
   split;[exact Fall|]. split;[exact St|]. exists Bs. split;[exact Ge|]. split;[exact Labels|]. intros l t.
   rewrite btoks_app,lin3w_wipe.ls_append. exact (evstep_trans _ _ _ _ (Cross l _) (Run _ t)).
Qed.
(* A turn by a fall: what the fresh register does with the fee g is the only thing left to say. An older word w stays with
   the tape below it. *)
Lemma fall_turn far P h lo r rs g w R j tok B : let x:=lastPaid P r rs in
 rowScan far P lo r rs -> (far=true -> (1<=j)%nat) -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> 15*(lowStart P x+raise P j)<8*scale P ->
 let '(ws,(q,n,T,v)):=stripFall far P j x in
 (fallsTo P j x ws q n T v -> lin3xu2_seek.halted P h (lowStart P x+raise P j) (P-j) n T v -> 2<=tok /\
  forall l Bs,ge2 Bs -> freshAt q n T v (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den (runsB P w R) 0inf) -[tm]->+ Walk l (Z.to_N v::Bs) (Z.to_N tok) B) ->
 lin3e675_drop.rowTurn P r rs (lin3e729_slots.slotRuns P (sixGap P,Some g,w) R) (trailRuns (dropped (ws++[v]) tok) B).
Proof.
 intros x Scan J1 H2 Lg W Top. pose proof (enter_fall far P h lo r rs j Scan J1 H2 Lg W Top) as Ent. fold x in Ent.
 destruct (stripFall far P j x) as [ws [[[q u] T] v]]. intro End.
 refine (lin3e675_drop.flat_turn P r rs (sixGap P) (Some g) None (runsB P w R) [(gapsOf P (removelast (newL P r rs)),None,None)] _ _ _ eq_refl).
 intros X Y s n Sn EX EY l. destruct (Ent s n Y Sn ltac:(lia)) as (Fall & St & Bs & HB & Lab & Run). destruct (End Fall St) as (Tok & Go).
 destruct Fall as (_ & All & V6 & _).
 assert (Good:ge2 (leftOf ws++Bs)).
 { apply Forall_app. split;[|exact HB]. apply Forall_rev,Forall_map. revert All. apply Forall_impl. intros z Hz. lia. }
 exists (Z.to_N v::leftOf ws++Bs),(Z.to_N tok),B. split.
 - unfold Arr. rewrite denZ_cons,denA_some. exact (evstep_progress_trans _ _ _ _ (Run l _) (Go l _ Good)).
 - split;[constructor;[lia|exact Good]|]. split;[lia|].
   replace (Z.to_N v::leftOf ws++Bs) with (rev (map Z.to_N (ws++[v]))++Bs) by (rewrite map_app,rev_app_distr;reflexivity).
   destruct (ws++[v]) as [|m ms] eqn:Ems;[destruct ws;discriminate|].
   rewrite gapsR_app,lin3xu9_price.gaps_many.
   assert (EX0:Z.to_N X=bigToken s n) by (unfold bigToken;lia). rewrite EX0.
   replace (Z.to_N (m-2)) with (Z.to_N m-2)%N by lia.
   pose proof (restore_row P r rs s n Bs (Z.to_N m) (trailRuns (map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)]) B) Lab) as RR.
   rewrite trailRuns_den,trailR_app,trailR_one in RR. replace (Z.to_N (tok-2)) with (Z.to_N tok-2)%N in RR by lia.
   refine (eq_trans RR _). unfold restored,dropped. cbn [map app].
   rewrite !denZ_cons. cbn [runsZ runsA runsB]. rewrite !trailRuns_den,!trailR_app,?trailR_one.
   replace (Z.to_N m-2)%N with (Z.to_N (m-2)) by lia.
   replace (Z.to_N tok-2)%N with (Z.to_N (tok-2)) by lia. cbn [trailR].
   rewrite ?trailR_app. cbn [trailR]. reflexivity.
Qed.
Theorem strip_turn far P h lo r rs g w T j : let x:=lastPaid P r rs in
 rowScan far P lo r rs -> (far=true -> (1<=j)%nat) -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 lin3e675_drop.rowTurn P r rs (lin3e729_slots.slotRuns P (sixGap P,Some g,w) T) (stripBack far P j x g (runsB P w T)).
Proof.
 intros x Scan J1 H2 Lg W On Fee. pose proof (fun tok B=>fall_turn far P h lo r rs g w T j tok B Scan J1 H2 Lg W (proj1 On)) as Turn. cbv zeta in Turn. fold x in Turn.
 unfold stripBack. destruct (stripFall far P j x) as [ws [[[q u] Y] v]]. apply Turn. intros Fall St.
 destruct (lin3xu9_cast.short_after Lg W (proj2 On) Fall St) as (i & m & c & Bill & Go). destruct Fall as (_ & _ & V6 & _ & Sum & _).
 pose proof (short_cost P q u Y i m c ltac:(lia) Bill) as Small. unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Room:shortCost q u Y<=Z.of_N g-4) by (clear - Small Fee;lia).
 split;[pose proof (proj1 (proj2 (short_walk q u Y v i m c g [] 0inf (runsB P w T) Bill V6 Room)));lia|].
 intros l Bs _. destruct (short_walk q u Y v i m c g Bs l (runsB P w T) Bill V6 Room) as (Hg & _ & Out). exact (evstep_progress_trans _ _ _ _ (Go g _ _ Hg) Out).
Qed.
Theorem train_turn P h lo r rs g w T i : let x:=lastPaid P r rs in
 highScan P lo r rs -> (2<=h)%nat -> (h+S i<P)%nat -> apart P h x -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 lin3e675_drop.rowTurn P r rs (lin3e729_slots.slotRuns P (sixGap P,Some g,w) T) (leanBack P i x g (runsB P w T)).
Proof.
 intros x Scan H2 Lg W Hi Fell.
 pose proof (fun tok B=>fall_turn true P h lo r rs g w T (S i) tok B Scan ltac:(lia) H2 Lg W (lin3xu9_cast.beyond_strip P (S i) x ltac:(lia) Hi)) as Turn.
 cbv zeta in Turn. fold x in Turn. unfold leanBack. cbn [stripFall Nat.pred] in Turn. destruct (cascadeH P i x) as [ws [[[q u] Y] v]].
 apply Turn. intros (_ & _ & V6 & Hn & Sum & N0 & _) _. split;[lia|]. intros l Bs Good.
 replace (Z.to_N (Z.of_nat (6*Lp q+2))) with (N.of_nat (6*Lp q+2)) by lia.
 exact (place_end P q u Y v l Bs g _ ltac:(lia) N0 Fell V6 Good).
Qed.
End lin3xu2_row.

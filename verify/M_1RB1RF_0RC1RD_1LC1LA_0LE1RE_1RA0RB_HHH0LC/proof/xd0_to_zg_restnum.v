(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial d31_to_e16_pi
 d40_to_r20_jumpc d44_to_e24_end_p1 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e126_to_e402_gate
 e12_to_e17_bval e17_to_e19_step e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e213_to_e220_choice e224_to_e483_uniform e229_to_e302_slope
 e22_aend_to_aend e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e27_to_e38_up
 e27_to_xv8_fall e30_to_e40_chk e313_to_e593_input e35_to_e702_cancel e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e40_to_e108_tow
 e445_to_i49_final e448_to_f23_slots e491_to_e706_join e503_to_e538_tests e51_to_e111_item e674_to_i47_put e713_to_e722_cap e714_to_x04_gap
 e732_to_v12_mid e774_to_e775_short e774_to_xu8_good e775_law_to_law e775_to_w45_switch e775_to_xu2_fall e77_to_perf_ta exk_to_xt9_core m1_to_m2_reent
 v07_to_xb8_zeron.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xd0_room.
Import Individual62 lin3e9_unit lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_sz lin3e227_upper lin3e39_sz lin3e105_skel lin3e722_place lin3e723_intro
 lin3v07_zero lin3b1_jump lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4
 lin3e111_marg.BQ.
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Lemma bnE_form P : lin3e39_sz.ChSz P -> 1<=P -> (Z.of_N (lin3v07_zero.bnE (2*P+2))=8*Z.of_N (lin3b1_jump.LpN (2*P+2))+2-3*Z.of_nat (2*P+2))%Z.
Proof.
 intros (_ & K1 & _) P1. set (p:=2*P+2).
 assert (E:lin3e35_kap.kapG 1 (S p)=(N.of_nat (S p)-1)%N) by (replace (S p) with (2*P+3) by (unfold p;clear;lia);exact K1).
 change (lin3e35_kap.kapG 1 (1+p)=(N.of_nat (S p)-1)%N) in E.
 pose proof (lin3e35_kap.LpN_lin p) as D.
 rewrite lin3e35_kap.kapG_split in E by (clear - D P1;unfold p in *;lia).
 change (1+lin3e35_kap.kapG 2 p=N.of_nat (S p)-1)%N in E.
 pose proof (lin3e106_cons.Nfz_kap p ltac:(unfold p;clear;lia)) as F.
 unfold lin3v07_zero.bnE. rewrite lin3b1_jump.LpN_eq. clear - E F. lia.
Qed.
Local Open Scope Z_scope.
End lin3xd0_room.

Module lin3xu2_core.
(* The cascade as one part of a visit, for every strip index j. A climber of size P with price x meets the slot of a row. X = 4^P, A = chargeAt P x, w =
   15A/X.
   Strip j (`onStrip`, edges in `strip_edges`): (512 - 160/4^j) X < 15A <= (512 - 40/4^j) X, that is 352..472 (j = 0), 472..502, 502..509.5,
   509.5..511.375, ... -> 512.
   The visit leaves j + 1 markers, the token and the word WOv(2P+3-j). The marker index n and the value T are those of lin3e775_law.priceSeek at the
   lowered price x - (raise P j)/4 = x - (8X/3)(1 - 4^-j) (`lowered_seed`), and so is the token (`token_down`).
   There are two entries: `visitB` from the contact inside the slot (lin3xt9_core.ddSlot; needs 4x <= KR, w <= about 480) and `visitH` from the contact
   behind the surviving six-gap marker (`highSlot`; w > about 480), where the first two labels change places. No route or level enters; the residue
   enters only through `windowed` (lin3xu2_seed). *)
(* Numbers. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e9_inv
 lin3e12_ret lin3e12_place lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc lin3e35_kap lin3e38_sz lin3e772_index lin3e774_residue lin3e774_clock
 lin3e774_land lin3e525_tick lin3e775_drop lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3e775_walk
 lin3xu2_seed lin3xu2_seek lin3xu2_fall.
Local Opaque KR.
Definition onStrip P j x := 15*(lowStart P x+raise P j)<8*scale P /\ 8*scale P<=15*(lowStart P x+raise P (S j)).
Theorem strip_edges P j x : (j<=P)%nat ->
 onStrip P j x <-> (512*scale j-160)*scale P<15*chargeAt P x*scale j<=(512*scale j-40)*scale P.
Proof.
 intro J. unfold onStrip,lowStart.
 pose proof (raise_closed j P ltac:(lia)) as A. pose proof (raise_closed (S j) P ltac:(lia)) as B.
 pose proof (scale_pos j) as Q. replace (S P-S j)%nat with (P-j)%nat in B by lia. replace (S P-j)%nat with (S (P-j)) in A by lia.
 rewrite !scaleS in *. pose proof (scale_add j (P-j)) as E. replace (j+(P-j))%nat with P in E by lia.
 set (u:=scale (P-j)) in *. set (c:=chargeAt P x) in *. set (X:=scale P) in *. set (y:=scale j) in *.
 assert (F1:(512*y-160)*X=(512*X-160*u)*y) by (rewrite E;ring).
 assert (F2:(512*y-40)*X=(512*X-40*u)*y) by (rewrite E;ring).
 rewrite F1,F2,<-(Z.mul_lt_mono_pos_r y),<-(Z.mul_le_mono_pos_r _ _ y) by exact Q. split;intros [H1 H2];split;lia.
Qed.
Definition lowered P j x := x-raise P j/4.
Theorem lowered_seed P j x : lowStart P (lowered P j x)=lowStart P x+raise P j.
Proof.
 assert (E:exists c,raise P j=4*c).
 { generalize P. induction j as [|j IH];intro p;cbn [raise];[exists 0;reflexivity|].
   destruct (IH (p-1)%nat) as [c C]. exists (2*scale p+c). rewrite C,scaleS. ring. }
 destruct E as [c C]. unfold lowered,lowStart,chargeAt. rewrite C,(Z.mul_comm 4 c),Z.div_mul by lia. ring.
Qed.
Theorem token_down q n T : (2<=q+n)%nat -> shortToken q n T=shortToken (S q) n T.
Proof.
 intro H. unfold shortToken,shortE,evenValue,afterValue. change (Z.of_nat (hdd true)) with 0.
 replace (S q+n-2)%nat with (S (q+n-2)) by lia. rewrite !scaleS.
 assert (E:scale n*scale q=16*scale (q+n-2)).
 { change 16 with (scale 2). rewrite <-!scale_add. f_equal. lia. }
 set (w:=scale (q+n-2)) in *. set (c:=6*Z.of_N (LpN n)-6).
 replace (scale n*(T+4*(4*scale q)+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+16*(scale n*scale q)) by (unfold c;ring).
 replace (scale n*(T+4*scale q+6*Z.of_N (LpN n)-6)) with (scale n*(T+c)+4*(scale n*scale q)) by (unfold c;ring).
 rewrite E. lia.
Qed.
Theorem token_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortToken (P-j+(P-n)) n T=shortToken (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|].
 rewrite <-IH by lia. rewrite token_down by lia. f_equal. lia.
Qed.

(* The fall, from the two entries. *)
Definition cascade P j x := let '(n,T,v):=priceSeek P x in later j (P+(P-n)) n T v.
Definition cascadeH P i x := let '(n,T,v):=seek P (lowStart P x+2*scale (S P)) (KR P-3*x+6) in later i (P-1+(P-n)) n T v.
Definition sixLabel P := 6*Z.of_N (LpN P)+2.
Definition fallsTo P j x ws q n T v :=
 length ws=j /\ Forall (fun m=>6<=m) ws /\ 6<=v /\ (1<=n<=P)%nat /\ (q+n=P+P-j)%nat /\ T< -marginSize P /\ (n,T)=fst (priceSeek P (lowered P j x)).
Lemma price_label P x v : fst (priceSeek P x)=fst (seek P (lowStart P x) v).
Proof. unfold priceSeek. apply seek_label. Qed.

Lemma cascade_run P h x j a b G :
 (2<=h)%nat -> windowed P h x -> (h+j<P)%nat -> 15*(lowStart P x+raise P j)<8*scale P ->
 lowAim P a G=lowStart P x -> label a b=KR P-3*x+6 -> (a<=LpN (S P))%N -> (0<=lowStart P x -> (2<=a)%N) -> (6<=G)%N ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 halted P h (lowStart P x+raise P j) (P-j) n T v /\ q=(P-j+(P-n))%nat /\ fallsTo P j x ws q n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top E U B I G6. pose proof (raise_nonneg j P) as Rn.
 destruct (window_seed P h x _ W (reseed_start P h x)) as [D Good]. pose proof (proj1 D) as Size.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a G)) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a G<scale (S (S P))) by (rewrite E,!scaleS;pose proof (scale_pos P);lia).
 pose proof (seek_low P h _ P D Good ltac:(lia) P O P a b G Tr ltac:(lia) ltac:(lia) Cap B G6 ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. unfold cascade.
 pose proof (price_label P x (KR P-3*x+6)) as PL0.
 pose proof (seek_stop P (lowStart P x) (KR P-3*x+6)) as Stp. unfold priceSeek in *.
 pose proof (seek_shift (raise P j) Rn P (lowStart P x) (KR P-3*x+6) 0) as Sh.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St Run].
 assert (N0:(n0<=P)%nat) by (unfold halted in St;lia).
 pose proof (later_run P h H2 j P (lowStart P x) n0 T0 v0 (windowed_all P h x _ W (reseed_start P h x)) ltac:(lia) St Top) as L.
 pose proof (later_closed j (P+(P-n0)) n0 T0 v0 ltac:(clear - H2 J Size;lia) Stp) as C.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[exact Len|]. split;[exact All|]. split;[tauto|]. split;[lia|]. split;[(clear - H2 J Ln Q Size St2;lia)|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite Sh,(raise_scale (P-n0) j P) by lia. reflexivity.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.
(* the register stands in its upper half here (a is near 2 LpN P), so only the value below zero is asked, not the lower head digit *)
Definition highSlot P x a b G := (6<=G)%N /\ (a<=2*LpN P)%N /\ lowStart P x+2*scale (S P)<0 /\
 lowAim (P-1) a G=lowStart P x+2*scale (S P) /\ label a b=KR P-3*x+6.
Lemma seek_neg n T v : T<0 -> seek n T v=(n,T,v).
Proof. intro H. destruct n as [|n];cbn [seek];[reflexivity|]. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.
Lemma cascadeH_run P h x i a b G :
 (2<=h)%nat -> windowed P h x -> (h+S i<P)%nat -> 15*(lowStart P x+raise P (S i))<8*scale P -> highSlot P x a b G ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ q=(P-S i+(P-n))%nat /\ fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top (G6 & Ha & Ng & E & U). cbn [raise] in Top. pose proof (raise_nonneg i (P-1)) as Rn.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 destruct (window_seed P h x _ W Rs) as [D Good]. pose proof (proj1 D) as Size.
 pose proof (scale_pos P) as X0.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ D (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Run:forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt (P-1+(P-P)) P s (KR P-3*x+6) l rr).
 { intros l rr. replace (P-1+(P-P))%nat with (P-1)%nat by lia. rewrite <-U,<-E.
   exact (low_descent (P-1) a b G P ltac:(lia) ltac:(replace (S (P-1)) with P by lia;exact Ha) G6 ltac:(rewrite E;lia) l rr). }
 unfold cascadeH. fold s.
 pose proof (seek_stop P s (KR P-3*x+6)) as Stp.
 pose proof (seek_shift (raise (P-1) i) Rn P s (KR P-3*x+6) 0) as Sh.
 rewrite (seek_neg P s _ Ng) in *.
 pose proof (later_run P h H2 i (P-1) s P s (KR P-3*x+6) (windowed_all P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia)) as L.
 pose proof (later_closed i (P-1+(P-P)) P s (KR P-3*x+6) ltac:(lia) Stp) as C.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 replace (s+raise (P-1) i) with (lowStart P x+raise P (S i)) in St2 by (unfold s;cbn [raise];ring).
 replace (P-1-i)%nat with (P-S i)%nat in * by lia.
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[cbn [length];lia|]. split;[constructor;[unfold sixLabel;pose proof (LpN_pos P);lia|exact All]|]. split;[tauto|]. split;[(clear - H2 J Ln Size St2;lia)|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite (raise_scale (P-P) i (P-1)),<-Sh by (clear - H2 J Size;lia). unfold s. cbn [raise]. do 2 f_equal. ring.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

(* The ends. *)
Lemma reseed_raise P h x i : forall r s,(h+i<=r)%nat -> reseed P h x s -> reseed P h x (s+raise r i).
Proof.
 induction i as [|i IH];intros r s H R;cbn [raise];[rewrite Z.add_0_r;exact R|].
 rewrite Z.add_assoc. apply IH;[lia|]. apply reseed_add;[exact R|lia].
Qed.
(* `start g l rr` reaches the shorter child whose bill is that of (q, n, T), behind the markers ws and v *)
Definition childOf (start:side -> side -> Q*tape) ws q n T v := exists i m,bill q n T true (T+scale (S q)) i m /\
 forall g l rr,(4100<=g)%N -> start l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g (ls l (btoks (leftOf ws))) rr.
Lemma strip_child P h x j q n T v :
 (2<=h)%nat -> (h+j<P)%nat -> windowed P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 halted P h (lowStart P x+raise P j) (P-j) n T v -> q=(P-j+(P-n))%nat -> shortEnd q n T v.
Proof.
 intros H2 J W Slope St Q. rewrite (raise_last j P),Z.add_assoc in Slope by lia. subst q.
 exact (short_end P h _ (P-j) n T v H2 (windowed_all P h x _ W (reseed_raise P h x j P _ ltac:(lia) (reseed_start P h x))) ltac:(lia) St Slope).
Qed.
Theorem visitB P h x a b e j :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> windowed P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v.
Proof.
 intros Rg H2 J W [E0 C] [Top Slope]. pose proof (raise_nonneg j P) as Rn.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_run P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as R.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_child P h x j q n T v H2 J W Slope St Q) as (i & m & Cost & End).
 exists i,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.
Theorem visitH P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> windowed P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v.
Proof.
 intros H2 J W Slot [Top Slope].
 pose proof (cascadeH_run P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_child P h x (S i) q n T v H2 J W Slope St Q) as (i0 & m & Cost & End).
 exists i0,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.

(* the other end: past the limit 512 X the register falls as a whole train of its own size.
   `fellAll`: the value after the last drop is below the cost of the whole train. *)
Definition fellAll q T := T+8*Z.of_N (LpN q)+6<=0.
Definition placeTape q n T g R := trRuns (dtr q) (endRuns (Z.to_N (-T-8*Z.of_N (LpN q)-6)) (runsA n (Some g) R)).
Theorem placeH P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> windowed P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 (fellAll q T -> forall l Bs g R,ge2 Bs ->
  pos (P-1) a b G P (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (Z.to_N v::leftOf ws++Bs) (N.of_nat (6*Lp q+2)) (placeTape q n T g R)).
Proof.
 intros H2 J W Slot Hi.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_run P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct F as (_ & All & V6 & Hn & Sum & N0 & _). intros Fell l Bs g R HB.
 assert (HB2:ge2 (leftOf ws++Bs)).
 { apply Forall_app. split;[|exact HB]. unfold leftOf. apply Forall_rev,Forall_map. inversion All;subst.
   match goal with X:Forall _ ws |- _ => revert X end. apply Forall_impl. intros z Hz. lia. }
 eapply evstep_progress_trans;[apply Run|]. rewrite <-ls_app3,<-btoks_app.
 exact (place_end P q n T v l _ g R ltac:(lia) ltac:(lia) N0 Fell V6 HB2).
Qed.
End lin3xu2_core.

Module lin3xu2_enter.
(* how a climber with price x > AP P comes to `highSlot`: it drops the marker of the last saved gap, the fresh register of size P stands
   in front of the slot marker with x cells left, drops the six-gap marker 6 LpN P + 2, and crosses the slot marker with size P - 1. The landing premise is LandG at size K = P - 1. Any residue class cl, no route.
   Also: `windowed` from a residue (root scale and row-three scale). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r19_jump lin3b2_rle lin3s3_ret lin3d25_train lin3d28_dd lin3s7_blk
 lin3e9_unit lin3e9_inv lin3e12_ret lin3e15_ucls lin3e17_law lin3e17_val lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3e28_merge
 lin3e35_kap lin3e35_cst lin3e35_size lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e772_index lin3e774_residue lin3e774_clock lin3e525_tick lin3e775_drop
 lin3e775_base lin3e775_seed lin3xu2_seed lin3xu2_core.
Local Opaque KR.
Lemma windowed_residue P h x c : digits P h (lowStart P x) -> x mod mZ h=c ->
 mwin false P h h (Z.to_N (chargeAt P c mod scale (S (S h))))=true -> windowed P h x.
Proof.
 intros D R W. split;[exact D|].
 assert (M4:scale (S (S h))=4*mZ h) by (rewrite scaleS;reflexivity).
 pose proof (mZ_pos h) as Pm. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as E. rewrite R in E.
 replace (chargeAt P x) with (chargeAt P c+x/mZ h*scale (S (S h))) by (unfold chargeAt;rewrite M4;lia).
 rewrite Z.mod_add by (rewrite M4;lia). exact W.
Qed.
Lemma windowed_root k x : (3<=k)%nat -> x mod mZ (k+5)=c2K k -> windowed (lin3e38_lvl.PL k 1) (k+5) x.
Proof.
 intros K R. apply (windowed_residue _ _ _ (c2K k));[|exact R|exact (lin3e38_win.mwin2_K k K)].
 exact (proj1 (lin3exk_contact.root_shift k x 24 K R)).
Qed.

(* the climber in front of the last saved marker: price x = what is left of the gap *)
Theorem enter_high cl P s n G x :
 RegSz P -> uOK cl=true -> URun cl -> (ue cl<=4096)%N -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=x -> 0<=x ->
 0<=UKg (P-1)-UKg P+x -> LandG cl (P-1) (Z.to_N (UKg (P-1)-UKg P+x)) -> 
 exists a b,highSlot P x a b (sixGap P-ue cl) /\
 forall l rr,cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr) -[tm]->*
  pos (P-1) a b (sixGap P-ue cl) P (ls l (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N])) rr.
Proof.
 intros Rg Ok Run Small Hs Ex X0 R0 Land.
 pose proof (proj1 Rg) as Big. pose proof (lin3e767_cross.ample P Rg) as Am.
 set (K:=(P-1)%nat) in *. assert (EP:P=S K) by (unfold K;lia).
 pose proof (UKg_C P) as UC. rewrite (UoN_R P Rg),(KdC_R P Rg) in UC.
 pose proof (UKg_gen K ltac:(lia)) as UK0. change (lin3e9_inv.kap K) with (kapG 3 K) in UK0.
 pose proof (KR_UKg K ltac:(lia)) as KK. pose proof (KR_KU K ltac:((clear - Big K; lia))) as KU0. pose proof (KR_R P Rg) as KP.
 pose proof (LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
 pose proof (kapG_le 3 K) as K3. pose proof (LpN_lin P) as Lin.
 assert (Six:Z.of_N (sixGap P)=6*Z.of_N (LpN P)) by (unfold sixGap;rewrite lin3e0_fastphi.LpF_eq;lia).
 set (G1:=(G-bOf (S P) s)%N). assert (EG:Z.of_N G1=x) by (unfold G1;(clear - Am Big Ex K LP LS Lin R0 Six UC UK0; lia)).
 destruct (fresh_gap K G1 (UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) ltac:(lia)) as [Hb Er]. rewrite <-EP in Hb,Er.
 replace (UKg K-UKg P+x) with (Z.of_N (G1-bOf P (freshN P))) in Land by lia. rewrite N2Z.id in Land.
 destruct Land as (u & hb & HL).
 assert (Unit:let s':=exSG cl K u hb in let n':=exNG cl K u hb in forall l rr,(s'<=2*LpN (S K))%N /\ (65<=n')%N /\
   3*Z.of_N s'+Z.of_N n'+3*(UKg K-(UKg P-x))=KU K /\ Z.of_N (bOf (S K) s')+Z.of_N (ue cl)-4=KR K-4*(UKg K-(UKg P-x)) /\
   cfgR l 2 (enc (phiO P (N.to_nat (freshN P)))) (tc t1 *> [S0]^^(N.to_nat G1) *> [S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> rr) -[tm]->*
   cfgR (ls l [2;N.to_nat (N.of_nat (6*Lp P+2))]%nat) (N.to_nat n') (enc (phiO P (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (sixGap P-ue cl)) *> rr)).
 { intros s' n' l rr. pose proof (eG_unit_w cl Ok Run K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia)) (freshN P) 2 G1 (sixGap P) l rr u hb) as Go.
   rewrite <-EP in Go. specialize (Go (fresh_le P) Hb HL Am). cbv zeta in Go. rewrite Er in Go. rewrite <-EP.
   destruct Go as (A1 & A2 & A3 & A4 & Go). split;[exact A1|]. split;[exact A2|]. split;[exact A3|]. split;[exact A4|].
   replace (N.to_nat (N.of_nat (6*Lp P+2))) with (6+3*N.to_nat (freshN P)+N.to_nat 2)%nat by (pose proof (fresh_block P);lia). exact Go. }
 cbv zeta in Unit.
 destruct (Unit 0inf 0inf) as (A1 & A2 & A3 & A4 & _).
 set (a:=exSG cl K u hb) in *. set (b:=exNG cl K u hb) in *.
 assert (EA:lowAim K a (sixGap P-ue cl)=lowStart P x+2*scale (S P)).
 { unfold lowAim,lowStart,chargeAt. rewrite (low_correction K ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))),(scaleS P). (clear - A4 Big EG Er G1 K KK LP LS Lin Six Small UC UK0 a; lia). }
 assert (EB:label a b=KR P-3*x+6) by (unfold label;(clear - A3 Am Big EG Er G1 Hb K K3 KK KP KU0 LP LS Lin Six UC UK0 a b; lia)).
 pose proof (LpN_S K) as LK. pose proof (kapG_le 3 P) as K3P.
 exists a,b. split.
 - unfold highSlot. fold K. split;[(clear - A4 Am Big EG Er G1 Hb K K3 KK LS Lin Six Small UC UK0 a; lia)|]. split;[rewrite EP;exact A1|]. split;[unfold lowStart,chargeAt;rewrite (scaleS P);(clear - Big EG Er G1 K LP LS Lin UC UK0; lia)|exact (conj EA EB)].
 - intros l rr.
   pose proof (flevel_bOf (S P) s G ltac:(lia) ltac:((clear - Am Big EG Er G1 Hb K K3 LS Lin Six UC UK0; lia))) as Ef.
   destruct (lin3s3_fdesc.flevel_spec (S P) t1 s G _ l (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat (sixGap P)) *> trainR (map N.to_nat (dtsN P)) rr)
      (or_intror eq_refl) ltac:((clear - Big; lia)) Hs Ef) as (_ & R1).
   eapply evstep_trans;[exact R1|]. replace (S P-1)%nat with P by (clear - Am Big EG Er G1 Hb K K3 LP LS Lin Six UC UK0; lia). fold G1.
   destruct (Unit (ls l [2;6+3*N.to_nat s+N.to_nat n]%nat) (trainR (map N.to_nat (dtsN P)) rr)) as (_ & _ & _ & _ & Go).
   unfold pos. rewrite <-EP. change (btoks [N.of_nat (6*Lp P+2);(6+3*s+n)%N]) with ([2;N.to_nat (N.of_nat (6*Lp P+2))]++btoks [(6+3*s+n)%N])%nat.
   rewrite ls_app3. cbn [btoks flat_map app]. replace (N.to_nat (6+3*s+n)) with (6+3*N.to_nat s+N.to_nat n)%nat by lia.
   replace (N.to_nat (freshN P)) with (2*Lp P-2)%nat in Go by (pose proof (fresh_block P);(clear - Am Big EG Er G1 H Hb K K3 LS Lin Six UC UK0; lia)).
   exact Go.
Qed.
End lin3xu2_enter.

Module lin3xu2_row.
(* The cascade as a visit of a row.  Any frame d, any row (rs any list, so any row index), no route, no level; the residue only through `windowed`.
   cascade_row  strip j, contact inside the slot marker (lin3xd0_row.shortScan);  high_row  strip S i, price past the slot marker (last landing at size P - 1, as in the lean law);
   lean_row     15A > 512 X: the register falls as a whole train of size q (the lean law's tape at i = 0). *)
(* the markers a visit leaves, first dropped first, then its token *)
Import lin3e15_ucls lin3e15_cross lin3e41_tow lin3e276_trail lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train
 lin3d28_dd lin3s3_ret lin3e12_ret lin3m2_ahalf lin3s7_blk lin3e8_arith lin3e9_ret lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_law lin3e17_val
 lin3e17_ret lin3e20_asc lin3e20_zone lin3e34_tr lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e280_gap
 lin3e672_lean lin3e774_residue lin3e38_lvl lin3e257_measured lin3e103_asc lin3e108_end lin3e772_index lin3e775_drop lin3e775_base lin3e775_clock
 lin3e775_law lin3e775_walk lin3xu2_seed lin3xu2_seek lin3xu2_fall lin3xu2_core lin3xu2_enter.
Definition dropped (ms:list Z) (tok:Z) := map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)].
Definition shortTape g R q n T := sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R.
Definition cascadeBack P j x g R := let '(ws,(q,n,T,v)):=cascade P j x in trailRuns (dropped (ws++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition highBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (shortToken q n T)) (shortTape g R q n T).
Definition leanBack P i x g R := let '(ws,(q,n,T,v)):=cascadeH P i x in trailRuns (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2))) (placeTape q n T g R).

Lemma gaps_many ms : forall m t,
 gapsR (rev (map Z.to_N (m::ms))) t=[S0]^^(N.to_nat (Z.to_N m-2)) *> trailR (map (fun m=>Z.to_N (m-2)) ms) ([S1]^^6 *> t).
Proof.
 intros m t. cbn [map]. rewrite gapsR_trail,map_map. do 2 f_equal. apply map_ext. intro z. lia.
Qed.
Lemma lift P r rs X Y s n g R Bs ms tok W :
 (1<=P)%nat -> X=Z.of_N (6+3*s+n) -> left_labels P rs r s n Bs -> ge2 Bs -> ms<>[] -> Forall (fun m=>6<=m) ms -> 2<=tok ->
 (forall l,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf))) -[tm]->+
   Walk l (rev (map Z.to_N ms)++Bs) (Z.to_N tok) W) ->
 AscWR P s n Y [(gapsOf P rs++[sixGap P],Some g,None)] R (Z.to_N X) [(gapsOf P (removelast (newL P r rs)),None,None)] (trailRuns (dropped ms tok) W).
Proof.
 intros HP EX Lab HB Ne All Tok Run l F.
 exists (rev (map Z.to_N ms)++Bs),(Z.to_N tok),W. split.
 - unfold Arr. rewrite denZ_cons,denA_some by exact HP. exact (Run l).
 - split;[apply Forall_app;split;[apply Forall_rev,Forall_map;revert All;apply Forall_impl;intros z Hz;lia|exact HB]|]. split;[lia|].
   destruct ms as [|m ms];[contradiction|].
   rewrite gapsR_app,gaps_many.
   assert (EX0:Z.to_N X=bigToken s n) by (unfold bigToken;lia). rewrite EX0.
   pose proof (restore_row P r rs s n Bs (Z.to_N m) (trailRuns (map (fun m=>Z.to_N (m-2)) ms++[Z.to_N (tok-2)]) W) Lab) as RR.
   rewrite trailRuns_den,trailR_app,trailR_one in RR. replace (Z.to_N (tok-2)) with (Z.to_N tok-2)%N in RR by lia.
   refine (eq_trans RR _). unfold restored,dropped. cbn [map app].
   rewrite !denZ_cons. cbn [runsZ runsA runsB]. rewrite !trailRuns_den,!trailR_app,?trailR_one.
   replace (Z.to_N m-2)%N with (Z.to_N (m-2)) by lia.
   replace (Z.to_N tok-2)%N with (Z.to_N (tok-2)) by lia. cbn [trailR].
   rewrite ?trailR_app. cbn [trailR]. reflexivity.
Qed.
Definition labelsFit ws v := Forall (fun m=>6<=m) ws /\ 6<=v.
Lemma fit_all ws v : labelsFit ws v -> Forall (fun m=>6<=m) (ws++[v]).
Proof. intros [A B]. apply Forall_app. split;[exact A|constructor;[exact B|constructor]]. Qed.
Lemma marks_rev ws v (Bs:list N) : rev (map Z.to_N (ws++[v]))++Bs=Z.to_N v::leftOf ws++Bs.
Proof. rewrite map_app,rev_app_distr. reflexivity. Qed.
(* the shorter child's end, behind any markers *)
Lemma child_walk P start ws q n T v g R Bs :
 (q+n<=2*P)%nat -> 6<=v -> lin3e776_enough.enoughSlot P g -> childOf start ws q n T v ->
 5<=shortToken q n T /\ forall l,start (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
  Walk l (rev (map Z.to_N (ws++[v]))++Bs) (Z.to_N (shortToken q n T)) (shortTape g R q n T).
Proof.
 intros J V6 Fee (i & m & Bill & Run). pose proof (short_cost P q n T i m J Bill) as Small.
 unfold lin3e776_enough.enoughSlot in Fee. pose proof (scale_pos P) as X0.
 assert (Hg:(4100<=g)%N) by (clear - Fee X0;nia).
 assert (Room:shortCost q n T<=Z.of_N g-4) by (clear - Small Fee;lia).
 split;[exact (proj1 (short_walk q n T v i m g Bs 0inf R Bill Hg V6 Room))|]. intro l.
 rewrite marks_rev. pose proof (Run g (ls l (btoks Bs)) (den R 0inf) Hg) as Go.
 rewrite <-ls_app3,<-btoks_app in Go.
 exact (progress_trans _ _ _ _ Go (proj2 (short_walk q n T v i m g (leftOf ws++Bs) l R Bill Hg V6 Room))).
Qed.

Theorem cascade_row d r rs g R j :
 let P:=dP d in let x:=lastPaid P r rs in
 lin3xd0_row.shortScan d r rs -> (2<=dh d)%nat -> (dh d+j<P)%nat -> windowed P (dh d) x -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (lin3xd0_row.cross_short d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & Cr & E0 & CD & Labels).
 fold P in Cr,CD,Labels. fold x in CD. destruct Cr as (Ge & _ & Cross).
 pose proof (visitB P (dh d) x a b (ue (dcl d)) j Reg H2 Lg W (conj E0 CD) On) as V. unfold cascadeBack.
 destruct (cascade P j x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R Bs ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs (ws++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - destruct ws;discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. unfold lin3e230_enter.upAt. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.

(* a paid contact v at size P: it lands and the marker behind it is long.  Asked of every contact but the last: the last, x, is past the last landing of size P
   (x > AP P), so asking it there would make the premise empty; it lands at size P - 1 instead. *)
Definition paidAt d v := let P:=dP d in dlo d<=v<=AP P /\ LandG (dcl d) P (Z.to_N v).
Definition highScan d r rs := let P:=dP d in let x:=lastPaid P r rs in
 LvD d /\ RegSz P /\ (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) /\
 Forall (fun v=>dlo d<=v<=AP P) rs /\ Forall (paidAt d) (removelast (newL P r rs)) /\
 0<=x /\ 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Lemma cross_front d r rs : let P:=dP d in
 LvD d -> (forall v,dlo d<=v<=AP P -> 4100<=KR P+4-3*v) -> Forall (fun v=>dlo d<=v<=AP P) rs -> Forall (paidAt d) (removelast (newL P r rs)) ->
 CrossG [dcl d] P r (gapsOf P rs) /\ trR (KR P) r (map gz (gapsOf P rs))=newL P r rs.
Proof.
 intros P D Gap. pose proof D as (_ & _ & _ & LO & _). revert r. induction rs as [|v rs IH];intros r Rs Paid.
 - split;[exact I|reflexivity].
 - pose proof (Forall_inv Rs) as V. pose proof (Gap v V) as Big. apply Forall_inv_tail in Rs.
   assert (Gv:gz (Z.to_N (KR P+4-3*v))=gOut (KR P) v) by (unfold gz,gOut;rewrite Z2N.id by lia;lia).
   change (newL P r (v::rs)) with (r::newL P (gOut (KR P) v+4*r-KR P) rs) in Paid |- *.
   assert (Ne:newL P (gOut (KR P) v+4*r-KR P) rs<>[]) by (unfold newL;destruct rs;discriminate).
   change (r::newL P (gOut (KR P) v+4*r-KR P) rs) with ([r]++newL P (gOut (KR P) v+4*r-KR P) rs) in Paid.
   rewrite removelast_app in Paid by exact Ne. cbn [app] in Paid.
   destruct (Forall_inv Paid) as [Bd Ld]. apply Forall_inv_tail in Paid. fold P in Bd,Ld.
   destruct (IH _ Rs Paid) as [Cr Tr]. unfold gapsOf in *. cbn [map CrossG trR]. rewrite Gv,Tr.
   split;[|reflexivity]. split;[lia|]. split;[exists (dcl d);split;[left;reflexivity|exact Ld]|]. split;[lia|exact Cr].
Qed.
Lemma enter_row d r rs s n Y :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (s<=2*LpN (S P))%N -> Z.of_N Y-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b G,ge2 Bs /\ left_labels P rs r s n Bs /\ highSlot P x a b G /\
 forall l t,lin3e230_enter.upAt P l s n Y (trailR (gapsOf P rs++[sixGap P]) (trainR (map N.to_nat (dtsN P)) t)) -[tm]->*
  pos (P-1) a b G P (ls l (btoks (N.of_nat (6*Lp P+2)::Bs))) t.
Proof.
 intros P x (D & Reg & Gap & Rs & Paid & X0 & R0 & Land) S0 Er. fold P in Reg,Gap,Rs,Paid. fold P in X0,R0,Land. fold x in X0,R0,Land.
 pose proof D as (HP & _ & (Ok & Run & Bound) & LO & _).
 fold P in HP. assert (K4:(4<=P)%nat) by (destruct Reg as [T _];lia).
 destruct (cross_front d r rs D Gap Rs Paid) as [V Q]. fold P in V,Q.
 assert (Xl:rAt (KR P) r (map gz (gapsOf P rs))=x) by (rewrite <-trR_last,Q;reflexivity).
 rewrite <-Er in V.
 destruct (crossU_run (dcl d) P Ok Run ltac:(lia) ltac:(lia) (gapsOf P rs) s n Y S0 V) as (Bs & s1 & n1 & (Ge & Hs1 & Cross) & Last & Lab).
 rewrite Er in Last,Lab. rewrite Xl in Last. rewrite Q in Lab.
 destruct (enter_high (dcl d) P s1 n1 (geOf (dcl d) Y (gapsOf P rs)) x Reg Ok Run ltac:(lia) Hs1 Last X0 R0 Land) as (a & b & Slot & Go).
 exists ((6+3*s1+n1)%N::Bs),a,b,(sixGap P-ue (dcl d))%N. split;[constructor;[lia|exact Ge]|]. split.
 - unfold left_labels. cbn [rev]. rewrite map_app. cbn [map]. rewrite Lab. f_equal. rewrite (KR_KU P ltac:(lia)). reflexivity.
 - split;[exact Slot|]. intros l t. rewrite trailR_app,trailR_one. unfold lin3e230_enter.upAt.
   eapply evstep_trans;[apply Cross|].
   change (N.of_nat (6*Lp P+2)::(6+3*s1+n1)%N::Bs) with ([N.of_nat (6*Lp P+2);(6+3*s1+n1)%N]++Bs). rewrite btoks_app,ls_app3. apply Go.
Qed.
Lemma six_label P : N.of_nat (6*Lp P+2)=Z.to_N (sixLabel P).
Proof. unfold sixLabel. rewrite LpN_eq. lia. Qed.
Lemma high_side P ws v (Bs:list N) : rev (map Z.to_N ((sixLabel P::ws)++[v]))++Bs=rev (map Z.to_N (ws++[v]))++N.of_nat (6*Lp P+2)::Bs.
Proof. rewrite six_label. cbn [app map rev]. rewrite <-app_assoc. reflexivity. Qed.
Theorem high_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros P x Scan H2 Lg W On Fee X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (visitH P (dh d) x a b G i H2 Lg W Slot On) as V. unfold highBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Kid].
 destruct (child_walk P _ ws q u T v g R (N.of_nat (6*Lp P+2)::Bs) ltac:(lia) V6 Fee Kid) as [Tok Run].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (shortToken q u T) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side. exact (evstep_progress_trans _ _ _ _ (Cross l _) (Run l)).
Qed.
Theorem lean_row d r rs g R i :
 let P:=dP d in let x:=lastPaid P r rs in
 highScan d r rs -> (2<=dh d)%nat -> (dh d+S i<P)%nat -> windowed P (dh d) x -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros P x Scan H2 Lg W Hi Fell X Y s n Sn E B. pose proof Scan as (_ & Reg & _). fold P in Reg.
 destruct (enter_row d r rs s n Y Scan Sn ltac:(fold P;lia)) as (Bs & a & b & G & Ge & Labels & Slot & Cross).
 fold P in Labels,Slot,Cross. fold x in Slot.
 pose proof (placeH P (dh d) x a b G i H2 Lg W Slot Hi) as V. unfold leanBack.
 destruct (cascadeH P i x) as [ws [[[q u] T] v]]. destruct V as [(Len & All & V6 & Hn & Sum & _) Go].
 apply (lift P r rs X Y s n g R Bs ((sixLabel P::ws)++[v]) (Z.of_nat (6*Lp q+2)) _ ltac:(pose proof (proj1 Reg);lia) ltac:(symmetry;exact E) Labels Ge).
 - discriminate.
 - exact (fit_all _ _ (conj All V6)).
 - lia.
 - intro l. rewrite high_side,marks_rev. replace (Z.to_N (Z.of_nat (6*Lp q+2))) with (N.of_nat (6*Lp q+2)) by lia.
   refine (evstep_progress_trans _ _ _ _ (Cross l _) (Go Fell l _ g R _)). constructor;[lia|exact Ge].
Qed.
End lin3xu2_row.

Module lin3xu2_inst.
(* The frames in use meet the premises of the cascade: the frames of the root and of row two (scale P2, modulus h = k + 5) and that of row three (scale
   P4, h = k + 9). The landing premise of the high entry follows from the frame's residue (`high_land`). *)
(* the last landing, from the frame's residue *)
Import lin3e15_ucls lin3e15_cross lin3e41_tow lin3e276_trail lin3e316_wide lin3e9_unit lin3e9_inv lin3e11_inv lin3e34_tr lin3e108_end lin3e227_upper
 lin3e525_tick lin3e525_pass lin3e40_cross lin3e767_cross lin3e38_sz lin3e223_place lin3e672_lean lin3e672_budget lin3e774_residue lin3e772_index
 lin3e38_lvl lin3e38_k2 lin3e257_measured lin3e103_asc lin3xu2_seed lin3xu2_fall lin3xu2_core lin3xu2_enter lin3xu2_row.
Theorem high_land d x : let P:=dP d in
 wide d -> (2<=P)%nat -> (dh d<=P-1)%nat -> x mod mZ (dh d)=dc d -> RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1)) ->
 0<=UKg (P-1)-UKg P+x /\ LandG (dcl d) (P-1) (Z.to_N (UKg (P-1)-UKg P+x)).
Proof.
 intros P W P2 H R B. replace (UKg (P-1)-UKg P+x) with (UKg (P-1)-(UKg P-x)) by ring.
 exact (lower_landing d x (P-1) W ltac:(unfold leanAt;fold P;split;[lia|split;[exact H|exact (conj R B)]])).
Qed.
(* any row whose frame has the root's scale and residue (rows of lin3e257_measured.lowD) *)
Theorem cascade_low ka w r rs g R j :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+j<P)%nat -> lin3xd0_row.shortScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P j x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (cascadeBack P j x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (cascade_row d r rs g R j Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem high_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (highBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fee. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (high_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fee).
Qed.
Theorem lean_low ka w r rs g R i :
 let d:=lowD ka w in let P:=dP d in let x:=lastPaid P r rs in
 (3<=ka)%nat -> (ka+5+S i<P)%nat -> highScan d r rs -> x mod mZ (dh d)=dc d -> 512*scale P<15*chargeAt P x ->
 (let '(_,(q,_,T,_)):=cascadeH P i x in fellAll q T) ->
 walks P r [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P r rs)),None,None)] (leanBack P i x g R).
Proof.
 intros d P x K J Scan Md On Fell. change (dh d) with (ka+5)%nat in Md. change (dc d) with (c2K ka) in Md.
 exact (lean_row d r rs g R i Scan ltac:(change (dh d) with (ka+5)%nat;lia) J (windowed_root ka x K Md) On Fell).
Qed.
End lin3xu2_inst.

Module lin3xu3_num.
(* the numbers of the tape left by the shorter child, for the whole band 352 X < 15 A <= 472 X and every stopping size n of priceSeek.
   No route, no level: the register size P and the price x are variables. *)
Import lin3b1_jump lin3e35_hcr lin3e9_unit lin3e17_law lin3e38_sz lin3e105_skel lin3v07_zero lin3e93_sweep lin3e774_residue lin3e772_index
 lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_walk lin3e777_child lin3e35_kap lin3e20_zone lin3e9_inv.
Local Opaque p4 lin3e111_marg.BQ KR LpN cK qK.
Lemma seek_info : forall n T v, T mod 4=0 -> let '(u,Y,w):=seek n T v in
 (u<=n)%nat /\ Y mod 4=0 /\ (w-v) mod 4=0 /\ v<=w /\ w<=v+Z.max 0 T*(4*scale n-1).
Proof.
 induction n as [|n IH];intros T v M;cbn [seek].
 - split;[lia|]. split;[exact M|]. rewrite Z.sub_diag. split;[reflexivity|]. split;[lia|]. unfold scale. cbn. lia.
 - pose proof (scale_pos n) as S0. pose proof (scaleS n) as S1.
   destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[lia|]. split;[exact M|]. rewrite Z.sub_diag. split;[reflexivity|]. split;[lia|]. rewrite Z.max_l by lia. lia.
   + assert (M4:(4*T-2*scale (S n)) mod 4=0).
     { rewrite S1. replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring. apply Z.mod_mul. lia. }
     specialize (IH _ (v+3*T) M4). destruct (seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w].
     destruct IH as (I1 & I2 & I3 & I4 & I5). split;[lia|]. split;[exact I2|]. split.
     * replace (w-v) with (w-(v+3*T)+3*T) by ring. rewrite Z.add_mod,I3 by (clear;lia). rewrite Z.mul_mod,M by (clear; lia). reflexivity.
     * split;[lia|]. rewrite Z.max_r by lia. rewrite S1.
       assert (B:Z.max 0 (4*T-2*(4*scale n))*(4*scale n-1)<=4*T*(4*scale n-1)) by (apply Z.mul_le_mono_nonneg_r;(first [clear - A M S0 S1; lia | clear - S0; lia | lia])).
       rewrite S1 in I5. lia.
Qed.
(* where the search stops: the register size q = 2P-n, the last sum T negative and at most eight units of n below zero *)
Definition stopAt P n (T:Z) : Prop := (n<=P)%nat /\ (P<=2*n+3)%nat /\ T<0 /\ -8*scale n<=T.
Lemma square_split P n : (n<=P)%nat -> scale (P+(P-n))*scale n=scale P*scale P.
Proof. intro H. rewrite <-!scale_add. f_equal. lia. Qed.
(* the value of the shorter child's end *)
Lemma even_form P n T : (1<=n<=P)%nat -> let q:=(P+(P-n))%nat in let s:=scale n in
 15*shortE q n T=15*(-32*(s*T))+256*(s*s)-76.
Proof.
 intros N q s. unfold shortE,evenValue,afterValue. change (hdd true) with O. change (Z.of_nat 0+1) with 1.
 assert (E2:16*scale (q+n-2)=scale P*scale P).
 { replace (q+n-2)%nat with ((P-1)+(P-1))%nat by (unfold q;lia). rewrite scale_add.
   replace P with (S (P-1)) at 3 4 by lia. rewrite scaleS. ring. }
 pose proof (cK_closed n) as CK. replace (16^Z.of_nat (S n)) with (16*(s*s)) in CK.
 2:{ unfold s,scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. replace 16 with (4*4) at 3 by reflexivity. rewrite Z.pow_mul_l. reflexivity. }
 change (4^Z.of_nat (S n)) with (scale (S n)) in CK. rewrite scaleS in CK. fold s in CK.
 pose proof (pow4_L n) as L. change (4^Z.of_nat (S n)) with (scale (S n)) in L. rewrite scaleS in L. fold s in L.
 pose proof (square_split P n ltac:(lia)) as Sq. fold q s in Sq. rewrite scaleS. fold s.
 set (l:=Z.of_N (LpN n)) in *. set (c:=cK n) in *. set (z:=scale (q+n-2)) in *. set (sq:=scale q) in *.
 assert (Ls:s*(3*l)=s*(4*s-1)) by (f_equal;lia).
 replace (15*(2048*z*1+12-32*(s*(T+4*sq+6*l-6)-c))) with
   (1920*(16*z)+180-480*(s*T)-1920*(sq*s)-960*(s*(3*l))+2880*s+32*(15*c)) by ring.
 rewrite CK,Ls,E2,Sq. ring.
Qed.
Lemma rN_of g r : (r<4)%nat -> (rN g=r <-> Z.of_N g mod 4=Z.of_nat r).
Proof.
 intro H. unfold rN. split;intro E.
 - rewrite <-E,N_nat_Z,N2Z.inj_mod. reflexivity.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact E.
Qed.
Lemma cost_form P n T : lin3e39_sz.ChSz P -> (n<=P)%nat -> shortCost (P+(P-n)) n T=shortE (P+(P-n)) n T+6*Z.of_nat P+12.
Proof.
 intros (_ & K1 & _) N. unfold shortCost. cbv zeta. replace (P+(P-n)+n+3)%nat with (S (2*P+2)) by lia.
 rewrite lin3e35_cst.psiE_gen. pose proof (lin3e35_cst.cOv_gen (2*P+2)) as C.
 replace (S (2*P+2)) with (2*P+3)%nat in C |- * by lia. rewrite K1 in C. lia.
Qed.
(* the square of the stopping scale is at least X/16 *)
Lemma stop_square P n : (P mod 4=0)%nat -> (n<=P)%nat -> (P<=2*n+3)%nat -> scale P<=16*(scale n*scale n) /\ scale n<=scale P.
Proof.
 intros M L U. split.
 - rewrite <-scale_add. change 16 with (scale 2). rewrite <-scale_add. unfold scale. apply Z.pow_le_mono_r;[lia|].
   pose proof (Nat.div_mod P 4 ltac:(lia)). lia.
 - unfold scale. apply Z.pow_le_mono_r;lia.
Qed.
Lemma pnx_big P : p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)).
Proof.
 rewrite p4_eq. change (4^Z.of_nat (Pnx P)) with (scale (Pnx P)). unfold Pnx.
 replace (4*P+8)%nat with (((P+P)+(P+P))+8)%nat by lia. rewrite !scale_add. change (scale 8) with 65536. ring.
Qed.
Lemma token_form P n T : (1<=n<=P)%nat -> let q:=(P+(P-n))%nat in
 3*shortToken q n T=3*shortE q n T+8*scale n-32-6*Z.of_nat (n-1)-3*T-6*Z.of_nat q+30+6*Z.of_nat (2*P+3).
Proof.
 intros N q. unfold shortToken. pose proof (qK_closed (n-1)) as Q. change (4^Z.of_nat (S (S (n-1)))) with (scale (S (S (n-1)))) in Q.
 replace (S (S (n-1))) with (S n) in Q by lia. rewrite scaleS in Q. replace (q+n+3)%nat with (2*P+3)%nat by (unfold q;lia). lia.
Qed.
Lemma low_four P x : (2<=P)%nat -> lowStart P x mod 4=0.
Proof.
 intro H. unfold lowStart,chargeAt. replace P with (S (P-1)) at 1 by lia. rewrite scaleS.
 replace (24*(4*scale (P-1))-(12*Z.of_nat P+16+4*x)) with ((24*scale (P-1)-3*Z.of_nat P-4-x)*4) by ring. apply Z.mod_mul. lia.
Qed.
(* the two markers in front of the frozen word and the cost taken from the fee *)
Definition marksOK P (C0 G:N) : Prop :=
 (rN C0=3%nat /\ p4 P<=Z.of_N C0<=64*p4 (Pnx P)) /\ (rN G=0%nat /\ p4 P<=Z.of_N G<=64*p4 (Pnx P)).
Theorem back_marks P x n T v : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> x mod 4=3 -> 0<=x -> 352*scale P<15*chargeAt P x -> switchBand P x ->
 priceSeek P x=(n,T,v) -> stopAt P n T -> let q:=(P+(P-n))%nat in let cost:=shortCost q n T in
 marksOK P (Z.to_N (v-2)) (Z.to_N (shortToken q n T-2)) /\
 0<=cost<=274*(scale P*scale P) /\ cost mod 4=0 /\ 15*cost=480*(scale n*(-T))+256*(scale n*scale n)+90*Z.of_nat P+104.
Proof.
 intros R Ch M4 X3 X0 Lo Hi Sk (S1 & S2 & S3 & S4) q cost. unfold switchBand in Hi.
 pose proof (A_big P R) as Bg. pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *.
 destruct (stop_square P n M4 S1 S2) as (Sq & Sl). fold X in Sq,Sl.
 pose proof (even_form P n T ltac:(lia)) as EF. cbv zeta in EF. fold q in EF.
 pose proof (token_form P n T ltac:((clear - P0 S1 S2 q; lia))) as TF. cbv zeta in TF. fold q in TF.
 pose proof (cost_form P n T Ch S1) as CF. fold q in CF.
 pose proof (scale_pos n) as N0. set (s:=scale n) in *. set (E:=shortE q n T) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (U2:X*X<=X*X*(X*X)) by (rewrite <-(Z.mul_1_r (X*X)) at 1;apply Z.mul_le_mono_nonneg_l;clear - XX Bg;lia).
 assert (SX:s*s<=X*X) by (apply Z.mul_le_mono_nonneg;clear - N0 Sl;lia).
 assert (ST:s<=s*(-T) /\ s*(-T)<=8*(s*s)).
 { split;[rewrite <-(Z.mul_1_r s) at 1;apply Z.mul_le_mono_nonneg_l;(clear - N0 S3 s;lia)|]. replace (8*(s*s)) with (s*(8*s)) by ring. apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia). }
 replace (-32*(s*T)) with (32*(s*(-T))) in EF by ring.
 pose proof (seek_info P (lowStart P x) (KR P-3*x+6) (low_four P x ltac:((clear - P0; lia)))) as I. unfold priceSeek in Sk. rewrite Sk in I.
 destruct I as (_ & T4 & V4 & Vl & Vu). change (scale P) with X in Vu.
 assert (Lw:Z.max 0 (lowStart P x)<=X) by (unfold lowStart;fold X;(clear - Bg Lo X; lia)).
 assert (Vu2:v<=KR P-3*x+6+X*(4*X-1)).
 { refine (Z.le_trans _ _ _ Vu _). apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_r;(first [clear - Bg Lw X; lia | clear - Bg X; lia | clear - Lw X; lia | lia]). }
 replace (X*(4*X-1)) with (4*(X*X)-X) in Vu2 by ring.
 assert (Ae:chargeAt P x=12*Z.of_nat P+16+4*x) by reflexivity. rewrite Ae in Lo,Hi.
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity).
 assert (E4:E mod 4=0).
 { unfold E,shortE,evenValue. change (hdd true) with O. change (Z.of_nat 0+1) with 1.
   match goal with |- (2048*?a*1+12-32*?b) mod 4=0 => replace (2048*a*1+12-32*b) with ((512*a+3-8*b)*4) by ring end. apply Z.mod_mul. (clear; lia). }
 assert (Tk:shortToken q n T mod 4=2).
 { unfold shortToken. fold E. destruct (lin3v04_res.qK_res (n-1)) as [c Qc]. rewrite Qc. clear - E4 T4 S1 P0 S2. unfold q. clear - E E4 P0 S2 T4;lia. }
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). (clear - E E4 Ez T4 TF Tk q s; lia). }
 assert (NN:0<=Z.of_nat (n-1)<=Z.of_nat P /\ Z.of_nat (2*P+3)=2*Z.of_nat P+3 /\ Z.of_nat q<=2*Z.of_nat P) by (unfold q;(clear - E E4 EF P0 S1 S2 T4 TF Tk q s; lia)).
 split;[|unfold cost;rewrite CF;split;[(clear - Bg E E4 EF Hi LA Lo N0 NA P0 S1 S2 S3 S4 ST SX Sq T4 TF Tk X X3 XX q s; lia)|split;[|(clear - E E4 EF T4 s; lia)]]].
 - unfold marksOK. rewrite P4e,pnx_big. fold X.
   split;split.
   + apply (rN_of _ 3%nat ltac:(clear;lia)). rewrite Z2N.id by (clear - Bg E E4 EF Hi KE LA Lo T4 TF Tk V4 Vl X X3 q s; lia). change (Z.of_nat 3) with 3. destruct Md as [z Md]. clear - V4 X3 KE Md. lia.
   + rewrite Z2N.id by (clear - Bg E E4 EF Hi KE LA Lo T4 TF Tk V4 Vl X X3 q s; lia). (clear - Bg E E4 EF Hi KE LA Lo T4 TF Tk U2 V4 Vl Vu Vu2 X X3 XX q s; lia).
   + apply (rN_of _ 0%nat ltac:(clear;lia)). rewrite Z2N.id by (clear - Bg E E4 EF Hi LA Lo NA P0 S1 S2 S3 S4 ST Sq T4 TF Tk X X3 q s; lia). change (Z.of_nat 0) with 0. clear - Tk. lia.
   + rewrite Z2N.id by (clear - Bg E E4 EF Hi LA Lo NA P0 S1 S2 S3 S4 ST Sq T4 TF Tk X X3 q s; lia). (clear - Bg E E4 EF LA NA P0 S1 S2 S3 S4 ST SX Sl Sq T4 TF Tk U2 X XX q s; lia).
 - destruct Md as [z Md]. clear - E4 Md. lia.
Qed.
(* no older word behind: the rest of a rich fee holds the frozen child word (register size p = 2P+2) and leaves a payable gap *)
Definition restOK P (g1:N) (r:nat) : Prop :=
 (bnE (2*P+2)<=g1)%N /\ rN (g1-bnE (2*P+2))=r /\ p4 P<=Z.of_N (g1-bnE (2*P+2))<=64*p4 (Pnx P).
Lemma need_form P : RegSz P -> lin3e39_sz.ChSz P -> 3*Z.of_N (bnE (2*P+2))=512*(scale P*scale P)-18*Z.of_nat P-20.
Proof.
 intros R Ch. rewrite (lin3xd0_room.bnE_form P Ch ltac:(pose proof (proj1 R);lia)).
 pose proof (pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2))) with (scale (S (2*P+2))) in E.
 replace (S (2*P+2)) with ((P+P)+3)%nat in E by lia. rewrite !scale_add in E. change (scale 3) with 64 in E. lia.
Qed.
Theorem rest_ok P fee cost : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat ->
 446*(scale P*scale P)<=Z.of_N fee -> Z.of_N fee<=64*p4 (Pnx P) -> rN fee=3%nat -> 0<=cost<=274*(scale P*scale P) -> cost mod 4=0 ->
 restOK P (Z.to_N (Z.of_N fee-4-cost)) 3.
Proof.
 intros R Ch M4 Fl Fu Fr Cb C4. pose proof (need_form P R Ch) as Nd. pose proof (A_big P R) as Bg. pose proof (n_A P R) as NA.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity). apply (rN_of _ 3%nat ltac:(lia)) in Fr. change (Z.of_nat 3) with 3 in Fr.
 set (b:=bnE (2*P+2)) in *. pose proof (N2Z.is_nonneg b) as B0.
 assert (Rv:Z.of_N (Z.to_N (Z.of_N fee-4-cost))=Z.of_N fee-4-cost) by (apply Z2N.id;lia). unfold restOK. fold b. rewrite P4e.
 assert (Le:(b<=Z.to_N (Z.of_N fee-4-cost))%N) by (apply N2Z.inj_le;rewrite Rv;lia).
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). lia. }
 split;[exact Le|]. rewrite N2Z.inj_sub,Rv by exact Le. split;[|lia].
 apply (rN_of _ 3%nat ltac:(lia)). rewrite N2Z.inj_sub,Rv by exact Le. change (Z.of_nat 3) with 3. destruct Md as [z Md]. clear - Nd Fr C4 Md. lia.
Qed.
Lemma hold_big P G a : RegSz P -> lin3e288_reserve.rich P G -> 0<=a -> 4000*(scale P*scale P)<=Z.of_N (lin3e288_reserve.hold P G a).
Proof.
 intros R Rich A. unfold lin3e288_reserve.rich in Rich. rewrite p4_eq in Rich. change (4^Z.of_nat P) with (scale P) in Rich.
 pose proof (L_A P R) as LA. pose proof (A_big P R) as Bg. pose proof (LpN_lin P) as LB. change (4^Z.of_nat P) with (scale P) in LA,Bg.
 unfold lin3e288_reserve.hold,lin3e227_upper.tollL,gz. rewrite (KR_R P R),(UoN_R P R),(KdC_R P R).
 set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
End lin3xu3_num.

Module lin3xu9_res.
(* The residue of the price as a parameter.  The cascade's proof uses the digits of a seed at two places only:
   (land) while the value is >= 0 the register lands on a full word; (low) when it goes below zero one more climb is a complete child.
   `Residue G` is those two statements.  Instances: `res_good` (lin3e774_land.good: root, rows) and `res_goodE` (lin3v04_land.goodE: a stop).
   `run_shortG`: the fresh child's run over any Residue. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf
 lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone
 lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst
 lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill
 lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3e22_climb lin3e774_ready lin3e775_fit lin3e774_path
 lin3v04_land.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Opaque KR.
Definition closed h n M Y := complete h n M Y \/ completeE h n M Y.
Definition seedG (G:nat->nat->Z->Prop) p h s := digits p h s /\ (0<=s -> G p h s).
Definition shiftG (G:nat->nat->Z->Prop) p h x r := (2<=h /\ h<r<=p)%nat /\ seedG G p h x /\ G p h (x+scale (S r)).
Record Residue (G:nat->nat->Z->Prop) : Prop := {
 rs_land : forall p h x t n M T, seedG G p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W;
 rs_low : forall p h x r t n M T, shiftG G p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
  8*scale n<=15*(T+scale (S M)) -> T<0 -> 0<=T+scale (S M) /\ closed h n M (Z.to_N (T+scale (S M))) }.
Theorem res_good : Residue good.
Proof.
 split.
 - intros p h x t n M T [D G] C B U. exact (land_narrow p h x t n M T D G C ltac:(lia) U).
 - intros p h x r t n M T (R & [D G] & G2) C E L B N.
   assert (S0:shiftable p h x r) by (split;[lia|exact (conj D (conj G G2))]).
   destruct (lower_narrow p h x r t n M T S0 C E L B N) as [P K].
   exact (conj P (or_introl K)).
Qed.
Lemma clock_pos p h x t n T : digits p h x -> clock p x t n T -> 0<=T -> 0<=x.
Proof.
 intros _ [_ [_ R]] D. destruct t.
 - change (T=x) in R. lia.
 - destruct R as (m & P & V). pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
   destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia.
Qed.
Lemma scale_64 M : (3<=M)%nat -> exists v,scale M=64*v.
Proof. intro H. destruct (scale_div 3 M H) as [v V]. exists v. rewrite V. change (scale 3) with 64. ring. Qed.
Lemma entry_edge M T W : 0<=T -> entryOK W (Z.to_N T) -> (2<=M)%nat -> T<scale (S M) -> T+4<scale (S M).
Proof.
 intros A [E _] H B. destruct (scale_64 (S M) ltac:(lia)) as [v V].
 pose proof (N.div_mod (Z.to_N T+4) 64 ltac:(lia)) as D. rewrite E in D. lia.
Qed.
Lemma land_goodE p h x t n M T : seedG goodE p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W.
Proof.
 intros [Dig0 G] C B [D U].
 pose proof (clock_pos _ _ _ _ _ _ Dig0 C D) as X. pose proof (proj2 (G X)) as (_ & A & _ & En).
 pose proof (clock_left p h _ _ _ _ Dig0 C D) as J.
 destruct C as [P [Def R]]. destruct t as [|t].
 - change (T=x) in R. subst T. pose proof (entry_edge M x _ X En ltac:(lia) U) as Ed.
   destruct (entry_land M (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 A)))) ltac:(
     apply N2Z.inj_lt;rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia;exact Ed) En) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok M x _ ltac:(lia) F).
 - destruct R as (m & L & Y). set (M0:=(S p+S t)%nat) in *.
   assert (U0:T<scale (S M0)).
   { assert (scale (S M)<=scale (S M0)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
   assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M0)).
   { exact (slope_later p h (S t) n M0 (Z.to_N T) _ A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P eq_refl X D U0 L Y)). }
   assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (short_word M0 M _ (proj2 B) (proj2 F))) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem res_goodE : Residue goodE.
Proof.
 split;[exact land_goodE|].
 intros p h x r t n M T (R & [Dig G] & G2) C E L B Neg. pose proof (scale_pos n) as N0.
 split;[lia|]. destruct G2 as (_ & X2 & Sl & _ & En).
 pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. pose proof (proj1 Dig) as Sz. unfold marginSize in Gap.
 destruct C as (P & Def & A). destruct t as [|t].
 - right. change (T=x) in A. subst T. replace n with p in * by lia. replace M with r in * by lia.
   exact (narrow_firstE p h _ r X2 Sl En ltac:(lia) ltac:(lia) B ltac:(lia)).
 - left. destruct A as (m & J & V).
   refine (narrow_later p h _ (S t) n M _ m X2 Sl P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (W:scale (S M)=scale (S t)*scale (S r)) by (rewrite <-scale_add;f_equal;lia).
   rewrite W. clear - V. nia.
Qed.
Lemma closed_run h n M Y w G Tz : (1<=n)%nat -> (6<=G)%N -> Tz-Z.of_N (G-2)=Z.of_N Y -> closed h n M Y ->
 absF M Tz w G (dtsN n)=Some (ZF n M Y,2%N) /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros N0 H A [[C F]|[C F]];(split;[|exact F]);[exact (absF_CL n M Y w G Tz N0 H A C)|exact (absF_CLe n M Y w G Tz H A C)].
Qed.
Lemma through_closed h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> closed h n M (Z.to_N (aim w G+scale (S M))) -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos Cl.
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 destruct (closed_run h n M Y W g (Ev W) N0 H6 A Cl) as (Run & u & Nu & Form).
 set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|j];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb M W g _ _ _ false 0inf 0 0inf Big Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb M W g _ _ _ false l (3*N.to_nat (lowering M w)+c)%nat rr Big Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct n;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
Theorem run_shortG G p h x r : Residue G -> shiftG G p h x r ->
 forall n t M w g, clock p x t n (aim w g) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=g)%N ->
 8*scale n<=15*(aim w g+scale (S M)) -> aim w g<scale (S M) -> through h M n w g.
Proof.
 intros Rs Sh. pose proof Sh as (Size & Sd & _). pose proof (proj1 Sd) as Dig.
 induction n as [|n IH];intros t M w g C E L K Len I H B U;[lia|].
 pose proof (proj1 C) as Tot. pose proof (proj1 Dig) as Sz.
 destruct (Z_lt_ge_dec (aim w g) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
   destruct (rs_low G Rs p h x r t (S n) M _ Sh C E L B Neg) as [Pos Cl].
   exact (through_closed h M (S n) w g ltac:(lia) ltac:(lia) K Len I H ltac:(lia) Pos Cl).
 - assert (A:0<=aim w g) by lia.
   destruct (rs_land G Rs p h x t (S n) M _ Sd C ltac:(lia) (conj A U)) as [Z Hit].
   assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w g-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w g Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _ _).
   + rewrite Y. exact (next_clock _ _ _ _ _ C).
   + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
   + rewrite Y,(scaleS (S M)). pose proof (scale_pos (S n)). lia.
Qed.
Theorem finish_closed p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> closed h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros. match goal with X:closed _ _ _ _ |- _ => destruct X end;[eapply finish_child|eapply finish_childE];eassumption.
Qed.
End lin3xu9_res.

Module lin3xu9_cast.
(* The cascade of lin3xu2_seek, lin3xu2_fall and lin3xu2_core for any residue of the price: in place of the hypothesis `windowed` (digits of the price of
   a root or a row) stands `fam` over a parameter Rq with lin3xu9_res.Residue. Rq = good gives the theorems for roots and rows (`fam_windowed`), Rq =
   goodE those for a stop. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3xu9_res lin3e775_mark lin3r_rules lin3r_round
 lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk
 lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end
 lin3e24_law lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue
 lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk
 lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Local Opaque KR.
Lemma digits_h p h x : digits p h x -> (2<=h)%nat.
Proof.
 intros (_ & d0 & z0 & _ & _ & _ & M). destruct h as [|[|h]];[| |lia];exfalso;unfold marginSize in M;[change (scale 0) with 1 in M|change (scale 1) with 4 in M];lia.
Qed.
Definition fam (Rq:nat->nat->Z->Prop) P h x := forall s,reseed P h x s -> seedG Rq P h s.
Definition famAt (Rq:nat->nat->Z->Prop) p h s := forall c r,(h<r)%nat -> seedG Rq p h (s+c*scale (S r)).
Lemma fam_all Rq P h x s : fam Rq P h x -> reseed P h x s -> famAt Rq P h s.
Proof. intros W R c r H. exact (W _ (reseed_add P h x s c r R H)). Qed.
Lemma fam_windowed P h x : windowed P h x -> fam good P h x.
Proof. intros W s R. exact (window_seed P h x s W R). Qed.
Section Cast.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Local Notation fam := (fam Rq).
Local Notation famAt := (famAt Rq).
Local Notation fam_all := (fam_all Rq).
Theorem seek_lowG p h x r :
 seedG Rq p h x -> (h<r<=p)%nat ->
 forall n t q a b G,
 let T:=lowAim q a G in
 track p x t n T -> q=(r+t)%nat -> (h<n)%nat -> T<scale (S (S q)) ->
 (a<=LpN (S q))%N -> (6<=G)%N -> (0<=T -> (2<=a)%N) ->
 let '(u,Y,v):=seek n T (label a b) in
 halted p h x r u Y v /\
 forall l rr,pos q a b G n l rr -[tm]->* freshAt (r+(p-u)) u Y v l rr.
Proof.
 intros Sd R0. pose proof (proj1 Sd) as D. pose proof (digits_h _ _ _ D) as H2h. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t q a b G T C Q H Cap B F I;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   pose proof (reserve_big p q T ltac:(lia) N0) as Rs.
   replace (p-S n)%nat with t by lia. split.
   + unfold halted. replace (p-S n)%nat with t by lia. replace (r+t)%nat with q by lia.
     split;[lia|]. split;[exact C|]. split;[exact N0|]. split;[unfold label;lia|]. split;[exact Rs|].
     apply child_shift;(clear - H2h Q R0 Rs T;lia).
   + replace (r+t)%nat with q by lia. exact (low_descent q a b G (S n) ltac:(lia) ltac:(lia) F ltac:(fold T;lia)).
 - pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [J Left].
   destruct (rs_land Rq HR p h x t (S n) (S q) T Sd (proj1 C) ltac:(lia) (conj A Cap)) as (w & Hit).
   destruct (low_mark q n a b G w ltac:(clear - H2h Q R0;lia) ltac:(clear - H2h J Size Sum;lia) (conj (I A) B) F Hit)
      as (i & j & R & E & Pay & Run). fold T in E,Pay.
   assert (C1:track p x (S t) n (lowAim (S q) i (nextG n))).
   { rewrite E. exact (track_next _ _ _ _ _ C). }
   assert (F1:(6<=nextG n)%N) by (unfold nextG;pose proof (LpN_ge5 n ltac:(lia));lia).
   pose proof (IH (S t) (S q) i j (nextG n) C1 ltac:(clear - Q;lia) ltac:(clear - Left;lia)
      ltac:(rewrite E,(scaleS (S (S q)));pose proof (scale_pos (S n));(clear - Cap H0 T;lia)) (proj2 R) F1 (fun _=>proj1 R)) as Z.
   cbv zeta in Z. rewrite E,Pay in Z.
   destruct (seek n (4*T-2*scale (S n)) (label a b+3*T)) as [[u Y] v].
   destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ (Run l rr)) (Path l rr)).
Qed.

Theorem wrapG p h x r :
 seedG Rq p h x -> (2<=h<r /\ r<=p)%nat -> 15*(x+scale (S r))<8*scale p ->
 forall n t M w G c,
 track p x t n (aim w G) -> M=(r+t)%nat -> (h<n)%nat -> aim w G<scale (S M) ->
 okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 exists t1 n1 a b g,let q:=(r-1+t1)%nat in let T1:=lowAim q a g in
 track p (x+scale (S r)) t1 n1 T1 /\ (h<n1)%nat /\ T1<scale (S (S q)) /\ (2<=a<=LpN (S q))%N /\ (6<=g)%N /\
 seek n (aim w G+scale (S M)) (fullLabel M w c)=seek n1 T1 (label a b) /\
 forall l rr,fullAt w c G n l rr -[tm]->* pos q a b g n1 l rr.
Proof.
 intros Sd R0 Top. pose proof (proj1 Sd) as D. pose proof (digits_h _ _ _ D) as H2h. pose proof (proj1 D) as Size.
 induction n as [|n IH];intros t M w G c C E H Cap K L I F;[lia|].
 pose proof (proj1 (proj1 C)) as Sum.
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ D (proj1 C) ltac:(lia) Neg) as N0.
   destruct (wrap_now p M w G c (S n) ltac:(lia) K L I F N0) as (a & b & g & A & Hg & V & Lb & Run).
   exists t,(S n),a,b,g. cbv zeta. replace (r-1+t)%nat with (M-1)%nat by lia. replace (S (M-1)) with M by lia.
   rewrite V,Lb. split.
   + pose proof (track_shift _ _ _ _ _ _ C Top) as Z. rewrite <-scale_add in Z.
     replace (t+S r)%nat with (S M) in Z by lia. exact Z.
   + split;[exact H|]. split;[lia|]. split;[exact A|]. split;[exact Hg|]. split;[reflexivity|exact Run].
 - assert (A:0<=aim w G) by lia.
   pose proof (clock_left _ _ _ _ _ _ D (proj1 C) A) as [_ Left].
   assert (Big:(2<=M)%nat) by lia.
   destruct (rs_land Rq HR p h x t (S n) M _ Sd (proj1 C) ltac:(lia) (conj A Cap)) as [Z Hit].
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (LpN_ge5 n ltac:(lia)) as L5.
   assert (Y:aim Z (nextG n)=4*aim w G-2*scale (S n)).
   { unfold nextG,aim in *. unfold scale. pose proof (pow4_L n). lia. }
   assert (Run:forall l rr,exists c1,(N.of_nat c1+cellsW Z=c+cellsW w+G+4)%N /\
     fullAt w c G (S n) l rr -[tm]->+ fullAt Z (N.of_nat c1) (nextG n) n l rr).
   { intros l rr. destruct (mark M true w Z G (N.to_nat (6*LpN n)) l (N.to_nat c) (trainR (map N.to_nat (dtsN n)) rr)
        K L Big I F ltac:(lia) Hit) as (c1 & Price & Step).
     exists c1. rewrite N2Nat.id in Price. split;[exact Price|].
     unfold fullAt,nextG. rewrite Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
     replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia. exact Step. }
   destruct (Run 0inf 0inf) as (c1 & Price & _).
   assert (Lb:fullLabel (S M) Z (N.of_nat c1)=fullLabel M w c+3*(aim w G+scale (S M))).
   { pose proof (idx3 w (okG_fex w K)) as X1. pose proof (idx3 Z (okG_fex Z Ok)) as X2. rewrite L in X1. rewrite Lz in X2.
     pose proof (pow4_L M) as P1. pose proof (pow4_L (S M)) as P2. fold (scale (S M)) in P1. fold (scale (S (S M))) in P2.
     rewrite scaleS in P2. rewrite LpN_S in *. unfold aim in V |- *. unfold fullLabel. rewrite LpN_S. lia. }
   assert (C1:track p x (S t) n (aim Z (nextG n))) by (rewrite Y;exact (track_next _ _ _ _ _ C)).
   destruct (IH (S t) (S M) Z (nextG n) (N.of_nat c1) C1 ltac:(lia) ltac:(lia)
     ltac:(rewrite Y,(scaleS (S M));pose proof (scale_pos (S n));lia) Ok Lz Iz ltac:(unfold nextG;lia))
     as (t1 & n1 & a & b & g & Tr & Hn & Cp & Ha & Hg & Sk & Path).
   exists t1,n1,a,b,g. cbv zeta in *. split;[exact Tr|]. split;[exact Hn|]. split;[exact Cp|]. split;[exact Ha|]. split;[exact Hg|]. split.
   + rewrite <-Sk. cbn [seek]. rewrite (proj2 (Z.ltb_ge _ 0)) by (pose proof (scale_pos (S M));(clear - A H0;lia)).
     rewrite Y,Lb,(scaleS (S M)). f_equal. ring.
   + intros l rr. destruct (Run l rr) as (c2 & P2 & S2). replace c2 with c1 in S2 by lia.
     exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ S2) (Path l rr)).
Qed.

Theorem next_dropG p h s r n T v0 :
 (forall c,seedG Rq p h (s+c*scale (S r))) ->
 (2<=h /\ S h<r<=p)%nat -> halted p h s r n T v0 -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in
 let '(u,Y,v):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
 halted p h (s+2*scale (S r)) (r-1) u Y v /\
 forall l rr,freshAt q n T v0 l rr -[tm]->* freshAt (r-1+(p-u)) u Y v (ls l [2%nat;Z.to_nat v0]) rr.
Proof.
 intros Seeds R0 St Top q. unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & Aim).
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & Id & Ip & _).
 pose proof (scale_pos (S r)) as Sp.
 pose proof (Seeds 1) as D1. rewrite Z.mul_1_l in D1.
 pose proof (Seeds 2) as D2.
 assert (T1:track p (s+scale (S r)) (p-n) n (aim (childWord q) (Z.to_N (reserve q T)))).
 { rewrite Aim. pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Z. rewrite <-scale_add in Z.
   replace (p-n+S r)%nat with (S q) in Z by (unfold q;lia). exact Z. }
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 destruct (wrapG p h (s+scale (S r)) r D1 ltac:(clear - R0;lia) ltac:(clear - Top;lia) n (p-n) q (childWord q) (Z.to_N (reserve q T)) 2 T1 eq_refl
   ltac:(clear - L;lia) ltac:(rewrite Aim;(clear - N1 q;lia)) Ok Len Ip ltac:(clear - Id Ip Rs q;lia)) as (t1 & n1 & a & b & g & Tr1 & Hn & Cp & Ha & Hg & Sk & Path).
 cbv zeta in *.
 replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) in Tr1 by ring.
 pose proof (seek_lowG p h (s+2*scale (S r)) (r-1) D2 ltac:(lia) n1 t1 _ a b g Tr1 eq_refl Hn Cp (proj2 Ha) Hg (fun _=>proj1 Ha)) as Z.
 cbv zeta in Z. rewrite <-Sk in Z. rewrite Aim in Z.
 replace (fullLabel q (childWord q) 2) with (6*Z.of_N (LpN q)+2) in Z.
 2:{ unfold fullLabel. rewrite Id. pose proof (LpN_ge5 q ltac:(unfold q;lia)). lia. }
 replace (T+scale (S q)+scale (S q)) with (T+2*scale (S q)) in Z by ring.
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] v].
 destruct Z as [Cert Run]. split;[exact Cert|]. intros l rr.
 eapply evstep_trans;[|exact (Run _ rr)].
 unfold freshAt. pose proof (Path (ls l [2%nat;Z.to_nat v0]) rr) as Q. unfold fullAt in Q.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Q by lia. exact Q.
Qed.

Lemma famAt_up p h s r : famAt p h s -> (S h<r)%nat -> famAt p h (s+2*scale (S r)).
Proof.
 intros A H c r' H'. destruct (Nat.le_ge_cases r r') as [L|L].
 - destruct (scale_div (S r) (S r') ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2+c*v)*scale (S r)) by (rewrite V;ring).
   apply A;lia.
 - destruct (scale_div (S r') (S r) ltac:(lia)) as [v V]. replace (s+2*scale (S r)+c*scale (S r')) with (s+(2*v+c)*scale (S r')) by (rewrite V;ring).
   apply A;lia.
Qed.

Theorem later_runG p h : (2<=h)%nat -> forall j r s n T v,
 famAt p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p ->
 let '(ws,(q1,u,Y,w)):=later j (r+(p-n)) n T v in
 halted p h (s+raise r j) (r-j) u Y w /\ q1=(r-j+(p-u))%nat /\ (u<=n)%nat /\ length ws=j /\ Forall (fun m=>6<=m) ws /\
 forall l rr,freshAt (r+(p-n)) n T v l rr -[tm]->* freshAt q1 u Y w (ls l (btoks (leftOf ws))) rr.
Proof.
 intro H2. induction j as [|j IH];intros r s n T v Sd R0 St Top.
 - cbn [later raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[lia|]. split;[reflexivity|].
   split;[constructor|]. intros l rr. apply evstep_refl.
 - cbn [later]. cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (next_dropG p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 Run1].
   assert (V6:6<=v) by (unfold halted in St;tauto).
   assert (Bn:(n<=p)%nat) by (unfold halted in St;lia).
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (famAt_up p h s r Sd ltac:(lia)) ltac:(lia) St1 ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as (St2 & Q1 & Lu & Len & All & Run2).
   replace (s+(2*scale (S r)+raise (r-1) j)) with (s+2*scale (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by lia.
   split;[exact St2|]. split;[exact Q1|]. split;[lia|]. split;[cbn [length];(clear - H2 Le Len Lu R0;lia)|]. split;[constructor;assumption|].
   intros l rr. eapply evstep_trans;[apply Run1|].
   unfold leftOf in *. cbn [map rev]. rewrite btoks_app,ls_app3.
   replace (ls l (btoks [Z.to_N v])) with (ls l [2%nat;Z.to_nat v]) by (cbn [btoks flat_map app];do 3 f_equal;lia).
   apply Run2.
Qed.

Theorem short_endG p h s r n T v :
 (2<=h)%nat -> famAt p h s -> (h<r<=p)%nat -> halted p h s r n T v -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortEnd (r+(p-n)) n T v.
Proof.
 intros H2 Sd R0 St Slope. set (q:=(r+(p-n))%nat). unfold halted in St. cbv zeta in St. fold q in St.
 destruct St as (L & Tr & N0 & V6 & Rs & A).
 pose proof (scale_pos (S r)) as Sr. pose proof (scale_pos n) as Sn. pose proof (scale_pos p) as Sp.
 pose proof (Sd 0 r ltac:(lia)) as S0. rewrite Z.mul_0_l,Z.add_0_r in S0. pose proof (proj1 S0) as D0.
 pose proof (Sd 1 r ltac:(lia)) as S1. rewrite Z.mul_1_l in S1.
 destruct (Sd 2 r ltac:(lia)) as [_ G2]. specialize (G2 ltac:(clear - Slope Sp;lia)).
 assert (Size:(4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N).
 { destruct D0 as (_ & d0 & z0 & _ & _ & _ & M). apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia. }
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 assert (N1:T<0) by (unfold marginSize in N0;lia).
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (Eg:Z.to_nat (reserve q T)=N.to_nat g0) by (unfold g0;lia).
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0= -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia. unfold reserve. lia. }
 assert (Up:scale (p-n)*scale (S r)=scale (S q)) by (rewrite <-scale_add;f_equal;unfold q;lia).
 destruct (Z_le_gt_dec (8*scale p) (15*(s+scale (S r)))) as [Hi|Lo].
 - pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr) Hi) as Sl. rewrite Up in Sl.
   assert (Sh:shiftG Rq p h s r) by (split;[lia|exact (conj S0 (proj2 S1 ltac:(lia)))]).
   destruct (rs_low Rq HR p h s r (p-n) n q T Sh (proj1 Tr)
     eq_refl ltac:(lia) Sl N1) as [Pos Cl].
   destruct (finish_closed p h q n T true (T+scale (S q)) (childWord q) g0 2 v ltac:(lia) Size ltac:(unfold q;lia)
     ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A Pos Cl ltac:(change (hdd true) with O;lia)) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
 - pose proof (track_shift _ _ _ _ _ (scale (S r)) Tr ltac:(lia)) as Tr1. rewrite Up in Tr1.
   pose proof (proj1 (track_slope _ _ _ _ _ (scale (S r)) Tr1) ltac:(lia)) as Sl. rewrite Up in Sl.
   assert (G3:Rq p h (s+scale (S r)+scale (S r))) by (replace (s+scale (S r)+scale (S r)) with (s+2*scale (S r)) by ring;exact G2).
   assert (Sh:shiftG Rq p h (s+scale (S r)) r) by (split;[lia|exact (conj S1 G3)]).
   assert (J:through h q n (childWord q) g0).
   { refine (run_shortG Rq p h _ r HR Sh n (p-n) q (childWord q) g0 _ eq_refl ltac:(lia) Ok Len Id
       ltac:(unfold g0;lia) _ _).
     - rewrite A. exact (proj1 Tr1).
     - rewrite A. exact Sl.
     - rewrite A. clear - N1 q;lia. }
   destruct (finish_switch p h q n T _ (childWord q) g0 2 v ltac:(clear - H2 L;lia) Size ltac:(unfold q;(clear - H2 R0 Rs q;lia)) ltac:(unfold q;(clear - L R0 Rs q;lia))
     ltac:(unfold g0;(clear - Rs q;lia)) A J B) as (i & m & Cost & Path).
   exists i,m. split;[exact Cost|]. intros g l rr U. unfold freshAt. rewrite Eg. exact (Path g l rr U).
Qed.

Lemma cascade_runG P h x j a b G :
 (2<=h)%nat -> fam P h x -> (h+j<P)%nat -> 15*(lowStart P x+raise P j)<8*scale P ->
 lowAim P a G=lowStart P x -> label a b=KR P-3*x+6 -> (a<=LpN (S P))%N -> (0<=lowStart P x -> (2<=a)%N) -> (6<=G)%N ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 halted P h (lowStart P x+raise P j) (P-j) n T v /\ q=(P-j+(P-n))%nat /\ fallsTo P j x ws q n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top E U B I G6. pose proof (raise_nonneg j P) as Rn.
 pose proof (W _ (reseed_start P h x)) as Sd. pose proof (proj1 Sd) as D. pose proof (proj1 D) as Size.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a G)) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a G<scale (S (S P))) by (rewrite E,!scaleS;pose proof (scale_pos P);lia).
 pose proof (seek_lowG P h _ P Sd ltac:(lia) P O P a b G Tr ltac:(lia) ltac:(lia) Cap B G6 ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. unfold cascade.
 pose proof (price_label P x (KR P-3*x+6)) as PL0.
 pose proof (seek_stop P (lowStart P x) (KR P-3*x+6)) as Stp. unfold priceSeek in *.
 pose proof (seek_shift (raise P j) Rn P (lowStart P x) (KR P-3*x+6) 0) as Sh.
 destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St Run].
 assert (N0:(n0<=P)%nat) by (unfold halted in St;lia).
 pose proof (later_runG P h H2 j P (lowStart P x) n0 T0 v0 (fam_all P h x _ W (reseed_start P h x)) ltac:(lia) St Top) as L.
 pose proof (later_closed j (P+(P-n0)) n0 T0 v0 ltac:(lia) Stp) as C.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[exact Len|]. split;[exact All|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite Sh,(raise_scale (P-n0) j P) by lia. reflexivity.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

Lemma cascadeH_runG P h x i a b G :
 (2<=h)%nat -> fam P h x -> (h+S i<P)%nat -> 15*(lowStart P x+raise P (S i))<8*scale P -> highSlot P x a b G ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ q=(P-S i+(P-n))%nat /\ fallsTo P (S i) x (sixLabel P::ws) q n T v /\
 forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.
Proof.
 intros H2 W J Top (G6 & Ha & Ng & E & U). cbn [raise] in Top. pose proof (raise_nonneg i (P-1)) as Rn.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 destruct (W _ Rs) as [D Good]. pose proof (proj1 D) as Size.
 pose proof (scale_pos P) as X0.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ D (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Run:forall l rr,pos (P-1) a b G P l rr -[tm]->* freshAt (P-1+(P-P)) P s (KR P-3*x+6) l rr).
 { intros l rr. replace (P-1+(P-P))%nat with (P-1)%nat by lia. rewrite <-U,<-E.
   exact (low_descent (P-1) a b G P ltac:(lia) ltac:(replace (S (P-1)) with P by lia;exact Ha) G6 ltac:(rewrite E;lia) l rr). }
 unfold cascadeH. fold s.
 pose proof (seek_stop P s (KR P-3*x+6)) as Stp.
 pose proof (seek_shift (raise (P-1) i) Rn P s (KR P-3*x+6) 0) as Sh.
 rewrite (seek_neg P s _ Ng) in *.
 pose proof (later_runG P h H2 i (P-1) s P s (KR P-3*x+6) (fam_all P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia)) as L.
 pose proof (later_closed i (P-1+(P-P)) P s (KR P-3*x+6) ltac:(lia) Stp) as C.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct L as (St2 & Q & Ln & Len & All & Run2). destruct C as [C _].
 replace (s+raise (P-1) i) with (lowStart P x+raise P (S i)) in St2 by (unfold s;cbn [raise];ring).
 replace (P-1-i)%nat with (P-S i)%nat in * by lia.
 split;[exact St2|]. split;[exact Q|]. unfold halted in St2. split.
 - unfold fallsTo. split;[cbn [length];lia|]. split;[constructor;[unfold sixLabel;pose proof (LpN_pos P);lia|exact All]|]. split;[tauto|]. split;[lia|]. split;[lia|]. split;[tauto|].
   rewrite C,(price_label P _ 0),lowered_seed. rewrite Z.mul_1_r in Sh. rewrite (raise_scale (P-P) i (P-1)),<-Sh by lia. unfold s. cbn [raise]. do 2 f_equal. ring.
 - intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Run2 l rr)).
Qed.

Lemma strip_childG P h x j q n T v :
 (2<=h)%nat -> (h+j<P)%nat -> fam P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 halted P h (lowStart P x+raise P j) (P-j) n T v -> q=(P-j+(P-n))%nat -> shortEnd q n T v.
Proof.
 intros H2 J W Slope St Q. rewrite (raise_last j P),Z.add_assoc in Slope by lia. subst q.
 exact (short_endG P h _ (P-j) n T v H2 (fam_all P h x _ W (reseed_raise P h x j P _ ltac:(lia) (reseed_start P h x))) ltac:(lia) St Slope).
Qed.
Theorem visitBG P h x a b e j :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> fam P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v.
Proof.
 intros Rg H2 J W [E0 C] [Top Slope]. pose proof (raise_nonneg j P) as Rn.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_runG P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as R.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_childG P h x j q n T v H2 J W Slope St Q) as (i & m & Cost & End).
 exists i,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.
Theorem visitHG P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> fam P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v.
Proof.
 intros H2 J W Slot [Top Slope].
 pose proof (cascadeH_runG P h x i a b G H2 W J Top Slot) as R.
 destruct (cascadeH P i x) as [ws [[[q n] T] v]]. destruct R as (St & Q & F & Run). split;[exact F|].
 destruct (strip_childG P h x (S i) q n T v H2 J W Slope St Q) as (i0 & m & Cost & End).
 exists i0,m. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_progress_trans _ _ _ _ (Run l _) (End g _ rr Hg)).
Qed.

End Cast.
End lin3xu9_cast.

Module lin3xu9_mark.
(* The sizes of the dropped markers and of the last state, over any residue (the parameter of lin3xu9_cast).
   edge n T   : no marker absorbed yet, or the value is within one step below zero.
   drop_size  : before a further drop the register is at most of the size it started with.
   later_marks: every dropped marker lies in [6 LpN (r-j) + 2, 6 LpN p + 2 + 3 4^p] (the first one as given).
   last_small : at a short end 0 < -T <= 8 4^p and at least (p-3)/2 markers are left.  Register only. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3e775_mark lin3r_rules lin3r_round lin3t_round
 lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit
 lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law
 lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock
 lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Definition edge p n T := (n=p \/ -2*scale (S n)<=T) /\ T mod 4=0.
Lemma scale_mod n : (1<=n)%nat -> scale n mod 4=0.
Proof. intro H. destruct n as [|n];[lia|]. rewrite scaleS,Z.mul_comm. apply Z.mod_mul. lia. Qed.
Lemma mod4_add a b : a mod 4=0 -> b mod 4=0 -> (a+2*b) mod 4=0.
Proof. intros A B. rewrite Z.add_mod,Z.mul_mod,A,B by lia. reflexivity. Qed.
Lemma scale_mono a b : (a<=b)%nat -> scale a<=scale b.
Proof. intro H. unfold scale. apply Z.pow_le_mono_r;lia. Qed.
Lemma seek_edge n : forall T v,T mod 4=0 -> let '(u,Y,_):=seek n T v in (u=n /\ Y=T \/ -2*scale (S u)<=Y) /\ ((1<=u)%nat -> Y mod 4=0).
Proof.
 induction n as [|n IH];intros T v M;cbn [seek];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct (Z.ltb_spec T 0) as [N|A];[split;[left;split;reflexivity|intros _;exact M]|].
 destruct n as [|n].
 - cbn [seek]. split;[right;rewrite scaleS;change (scale 0) with 1;lia|lia].
 - assert (M1:(4*T-2*scale (S (S n))) mod 4=0) by (rewrite scaleS;replace (4*T-2*(4*scale (S n))) with ((T-2*scale (S n))*4) by ring;apply Z.mod_mul;lia).
   specialize (IH (4*T-2*scale (S (S n))) (v+3*T) M1).
   destruct (seek (S n) (4*T-2*scale (S (S n))) (v+3*T)) as [[u Y] w]. destruct IH as [[(E & F)|B] C].
   + split;[right;subst;lia|exact C].
   + exact (conj (or_intror B) C).
Qed.
(* The size of the register after a search. *)
Lemma seek_sizeU n : forall T v, 15*T<8*scale n -> T mod 4=0 ->
 let '(u,Y,w):=seek n T v in ((1<=u)%nat -> Y mod 4=0) /\ v<=w<=v+3*scale n.
Proof.
 induction n as [|n IH];intros T v C M.
 - cbn [seek]. split;[lia|]. pose proof (scale_pos 0). lia.
 - cbn [seek]. destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[intros _;exact M|]. pose proof (scale_pos (S n)). lia.
   + pose proof (scale_pos n) as S0. rewrite (scaleS n) in C |- *.
     specialize (IH (4*T-2*(4*scale n)) (v+3*T) ltac:(lia)
       ltac:(replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring;apply Z.mod_mul;lia)).
     destruct (seek n (4*T-2*(4*scale n)) (v+3*T)) as [[u Y] w]. destruct IH as (I1 & I2). split;[exact I1|]. lia.
Qed.
Lemma drop_size p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 15*(s+2*scale (S r))<8*scale p -> (r+(p-n)<=p)%nat.
Proof.
 intros R0 H [[E|E] _] Top;[lia|]. unfold halted in H. destruct H as (L & [_ Tr] & N0 & _).
 destruct (Nat.le_gt_cases (r+(p-n)) p) as [Ok|Bad];[exact Ok|exfalso].
 destruct (Nat.le_gt_cases (r+(p-n)) n) as [B|B];[lia|].
 pose proof (scale_pos (p-n)) as St.
 assert (U:scale (p-n)*scale (S r)=scale (S (r+(p-n)))) by (rewrite <-scale_add;f_equal;lia).
 pose proof (scale_mono (S (S n)) (S (r+(p-n))) ltac:(lia)) as V. rewrite (scaleS (S n)) in V. rewrite (scaleS n) in E,V. pose proof (scale_pos n).
 assert (F:15*T-8*scale n<= -30*scale (S (r+(p-n)))).
 { rewrite Tr,<-U. replace (-30*(scale (p-n)*scale (S r))) with (scale (p-n)*(-30*scale (S r))) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 lia.
Qed.
Lemma label_mono a b : (a<=b)%nat -> 6*Z.of_N (LpN a)+2<=6*Z.of_N (LpN b)+2.
Proof. intro H. pose proof (LpN_Z a) as A. pose proof (LpN_Z b) as B. fold (scale (S a)) in A. fold (scale (S b)) in B. pose proof (scale_mono (S a) (S b) ltac:(lia)). lia. Qed.
Section Marks.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Lemma later_marks p h lo hi : (2<=h)%nat -> 6*Z.of_N (LpN p)+2+3*scale p<=hi -> forall j r s n T v,
 famAt Rq p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> 15*(s+raise r j)<8*scale p -> edge p n T ->
 lo<=6*Z.of_N (LpN (r-j))+2 -> lo<=v<=hi ->
 let '(ws,(q,u,Y,w)):=later j (r+(p-n)) n T v in
 Forall (fun m=>lo<=m<=hi) ws /\ lo<=w<=hi /\ edge p u Y.
Proof.
 intros H2 Hi. induction j as [|j IH];intros r s n T v Sd R0 St Top Ed Lo V;cbn [later].
 - exact (conj (Forall_nil _) (conj V Ed)).
 - cbn [raise] in Top. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (drop_size p h s r n T v ltac:(lia) St Ed ltac:(lia)) as Q.
   pose proof (next_dropG Rq HR p h s r n T v (fun c=>Sd c r ltac:(lia)) ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   destruct Ed as [Ed M4]. pose proof (scale_mod (S q) ltac:((clear - q; lia))) as Ms.
   assert (M1:(T+2*scale (S q)) mod 4=0) by (apply mod4_add;assumption).
   pose proof (seek_edge n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) M1) as Se.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   assert (Slope:15*(T+2*scale (S q))<8*scale n).
   { destruct St as (Ln & Tr & _). destruct (Z_lt_le_dec (15*(T+2*scale (S q))) (8*scale n)) as [A|A];[exact A|exfalso].
     assert (U:scale (p-n)*(2*scale (S r))=2*scale (S q)) by (rewrite Z.mul_assoc,(Z.mul_comm _ 2),<-Z.mul_assoc,<-scale_add;do 2 f_equal;unfold q;lia).
     rewrite <-U in A. apply (track_slope _ _ _ _ _ _ Tr) in A. lia. }
   pose proof (seek_sizeU n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) Slope M1) as Sz.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 _]. destruct Sz as [_ Sz]. destruct Se as [Se Sm].
   assert (Un:(h<u0<=p)%nat) by (unfold halted in St1;tauto).
   assert (Ln:(n<=p)%nat) by (unfold halted in St;tauto).
   assert (Ed1:edge p u0 Y0).
   { split;[|apply Sm;(clear - H2 Q R0 Un q; lia)]. destruct Se as [(E1 & E2)|B];[|right;exact B].
     destruct Ed as [E|E];[left;(clear - E E1 H2 R0 Un; lia)|right]. subst u0 Y0. pose proof (scale_pos (S q)). lia. }
   pose proof (label_mono q p Q) as L1. pose proof (label_mono (r-S j) q ltac:(unfold q;(clear - H2 R0 Un; lia))) as L2. pose proof (scale_mono n p Ln) as S1.
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (famAt_up Rq p h s r Sd ltac:((clear - H2 Q R0 Un q; lia))) ltac:((clear - H2 Q R0 Un q; lia)) St1 ltac:(lia) Ed1
     ltac:(replace (r-1-j)%nat with (r-S j)%nat by (clear - H2 Q R0 Un q; lia);exact Lo) ltac:((clear - H2 Hi L1 L2 Lo Q R0 S1 Sz Un q; lia))).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;(clear - H2 Le Ln Q R0 Un q; lia)).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]]. destruct IH as (A & B & C).
   split;[constructor;[exact V|exact A]|]. exact (conj B C).
Qed.
End Marks.
Lemma last_small p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 8*scale p<=15*(s+2*scale (S r)) ->
 -T<=8*scale p /\ (p<=2*n+3)%nat.
Proof.
 intros R0 H [Ed _] Sl. unfold halted in H. destruct H as (L & Tr & N0 & _). pose proof (scale_mono n p (proj2 L)) as Mn.
 pose proof (scale_mono r p R0) as Mr. pose proof (scale_pos n) as N1. rewrite scaleS in Sl.
 destruct (Nat.eq_dec n p) as [E|E].
 - subst n. destruct Tr as [[_ [_ A]] _]. replace (p-p)%nat with O in A by lia. change (T=s) in A. split;lia.
 - destruct Ed as [Ed|Ed];[lia|]. rewrite scaleS in Ed. split;[lia|].
   pose proof (track_below _ _ _ _ _ Tr) as Bl. destruct Tr as [_ Tr]. pose proof (scale_pos (p-n)) as St.
   assert (F:scale (p-n)*1<=scale (p-n)*(8*scale p-15*s)) by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (scale (p-n)*(8*scale p-15*s)) with (-(scale (p-n)*(15*s-8*scale p))) in F by ring. rewrite <-Tr in F.
   destruct (Nat.le_gt_cases (p-n) (n+3)) as [Ok|Bad];[lia|exfalso].
   pose proof (scale_mono (4+n) (p-n) ltac:(lia)) as V. rewrite scale_add in V. change (scale 4) with 256 in V. lia.
Qed.
End lin3xu9_mark.

Module lin3xu9_price.
(* What stands behind the cascade, for any register size and any number j of drops.
   cost_sum   : the bill of the shorter child plus the room its frozen word needs is E + 8 L + 8: a multiple of 4 whatever the word's size is (the digit sums cancel).
   gap_range  : the gap in front of the word is that of the undropped price (lin3xu2_core.token_strip) and lies in the walk's range.
   marker_trail: the markers of the walk (lin3ya5_price.drop_walk) read as a trail (first one = the head). *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3xu9_res lin3e775_mark lin3r_rules lin3r_round
 lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk
 lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end
 lin3e24_law lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock
 lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_mark lin3e213_pair lin3e223_place lin3e35_kap.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation p4_eq := lin3e93_sweep.p4_eq.
Local Notation bneedG := lin3e126_foldz.bneedG.
Local Notation bnE := lin3v07_zero.bnE.
Local Opaque KR.
Lemma cells_two p : (2<=p)%nat -> Z.of_nat (lin3e51_wakef.fzcl p)=11+6*Z.of_nat p+Z.of_N (kapG 2 p) /\ Z.of_N (kapG 1 (S p))=1+Z.of_N (kapG 2 p) /\ 0<=Z.of_N (kapG 2 p)<=3*Z.of_nat p.
Proof.
 intro H. pose proof (LpN_ge5 p ltac:(lia)) as L5.
 split;[|split].
 - rewrite lin3e51_wakef.fzcl_eq. pose proof (lin3e98_real.fz_cells p ltac:(pose proof (LpN_eq p);lia)) as F. lia.
 - pose proof (kapG_split p 1 1 ltac:(lia) ltac:(lia)) as K. change (1+p)%nat with (S p) in K. change (cellsW (blkN p (LpN p-(1+N.of_nat 1))))%N with (kapG 2 p) in K. lia.
 - pose proof (kapG_le 2 p). lia.
Qed.
Lemma cost_sum q n T : let p:=(q+n+2)%nat in (1<=q+n)%nat ->
 (N.of_nat (lin3e51_wakef.fzcl p)<=?8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N=true /\
 shortE q n T<=shortCost q n T<=shortE q n T+5*Z.of_nat p+7 /\
 shortCost q n T+Z.of_N (bneedG p)=shortE q n T+8*Z.of_N (LpN (p-1))+8 /\
 shortCost q n T+Z.of_N (bnE p)=shortE q n T+8*Z.of_N (LpN p)+8.
Proof.
 intros p H. destruct (cells_two p ltac:(unfold p;lia)) as (F & K1 & K2).
 pose proof (LpN_lin (p-1)) as L1. pose proof (LpN_ge5 (p-1) ltac:(unfold p;lia)) as L5.
 assert (L2:(LpN p=4*LpN (p-1)+1)%N) by (replace p with (S (p-1)) at 1 by (unfold p;lia);rewrite LpN_S;lia).
 assert (C:(N.of_nat (lin3e51_wakef.fzcl p)<=8*lin3e0_fastphi.LpF (p-1)+4*N.of_nat p+12)%N) by (rewrite lin3e0_fastphi.LpF_eq;lia).
 assert (S0:shortCost q n T=shortE q n T+2*Z.of_nat p+7+Z.of_N (kapG 2 p)).
 { unfold shortCost. cbv zeta. replace (q+n+3)%nat with (S p) by (unfold p;lia). rewrite psiE_gen. pose proof (cOv_gen p). lia. }
 split;[apply N.leb_le;exact C|]. split;[lia|]. split.
 - rewrite S0. unfold bneedG. rewrite lin3e0_fastphi.LpF_eq in *. lia.
 - rewrite S0. unfold bnE. pose proof (lin3e98_frz0.frz_room0 p) as Fr. rewrite <-lin3e51_wakef.fzcl_eq in Fr. rewrite LpN_eq in *. lia.
Qed.
Lemma cost_pos q n T i m : bill q n T true (T+scale (S q)) i m -> 0<=shortCost q n T.
Proof.
 intros (I & C & F). set (P:=(q+n+3)%nat) in *. fold (shortE q n T) in C,F.
 pose proof (lin3r19_jump.used_psi (FE P tE) i i (or_introl eq_refl) ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U. rewrite N.sub_diag in U.
 assert (E:shortCost q n T=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)) by (unfold shortCost;fold P;lia). lia.
Qed.
Lemma even_mod4 q n T : shortE q n T mod 4=0.
Proof.
 unfold shortE,evenValue. change (hdd true) with O. set (s:=scale (q+n-2)). set (v:=afterValue n (T+scale (S q))).
 replace (2048*s*(Z.of_nat 0+1)+12-32*v) with ((512*s+3-8*v)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma scale_p4 n : p4 n=scale n. Proof. exact (p4_eq n). Qed.
Lemma tk_numbers X a p0 Y XX aa aT Pz qz T E qk tk :
 1000000<=X -> 0<=Pz<=X -> 1000000*X<=XX -> 4096*XX<=Y -> 0<a<=X -> 1<=p0<=a -> a<=aa<=XX -> a<= -aT -> -aT<=8*XX -> T<= -1 -> -T<=8*X ->
 15*E= -(480*aT)+256*aa-76 -> 0<=qk<=8*X -> tk=E+qk-T-2*qz+10+2*(2*Pz+3) -> 0<=qz<=2*Pz ->
 p0+2<=tk<=64*Y+2.
Proof. intros. split;lia. Qed.
Theorem gap_range ka j q n T : let P:=PK ka in let tk:=shortToken q n T in
 (j<=P)%nat -> q=(P-j+(P-n))%nat -> (1<=n<=P)%nat -> (P<=2*n+3)%nat -> T<=-1 -> -T<=8*scale P -> T mod 4=0 ->
 4096*(scale P*scale P)<=p4 (upperP ka) -> Z.of_nat P<=scale P -> 1000000<=scale P ->
 p4 (P0K ka)+2<=tk<=64*p4 (upperP ka)+2 /\ tk mod 4=2.
Proof.
 intros P tk J Q N Nl T0 T8 Tm Up PX XB. set (X:=scale P) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 unfold tk. rewrite Q,(token_strip P n T j ltac:(clear - N P;lia) J ltac:(clear - N P Pe;lia)). set (q1:=(P+(P-n))%nat).
 assert (J1:(q1+n=2*P)%nat) by (unfold q1;lia).
 pose proof (lin3xh4_merge.even_value P q1 n T J1 ltac:(lia)) as EV.
 pose proof (lin3xh4_merge.token_mod P q1 n T J1 ltac:(lia) Tm) as Tk. split;[|exact Tk].
 pose proof (scale_pos n) as N0. pose proof (scale_mono n P ltac:(clear - N P;lia)) as Nx. fold X in Nx.
 pose proof (qK_closed (n-1)) as Eq. replace (S (S (n-1))) with (S n) in Eq by (clear - J1 N P Pe q1;lia). fold (scale (S n)) in Eq. rewrite scaleS in Eq.
 pose proof (scale_mono (P0K ka) n ltac:(lia)) as P0n. rewrite <-scale_p4 in P0n. pose proof (scale_pos (P0K ka)) as P1. rewrite <-scale_p4 in P1.
 assert (AA:scale n<=scale n*scale n<=X*X) by (split;[rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;(clear - N0;lia)|apply Z.mul_le_mono_nonneg;(clear - N0 Nx X;lia)]).
 assert (AT:scale n<= -(scale n*T)) by (rewrite <-Z.mul_opp_r;rewrite <-(Z.mul_1_r (scale n)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (AU: -(scale n*T)<=8*(X*X)) by (rewrite <-Z.mul_opp_r;replace (8*(X*X)) with (X*(8*X)) by ring;apply Z.mul_le_mono_nonneg;(clear - N0 Nx T0 T8 X;lia)).
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;(clear - X XB;lia)).
 assert (P01:1<=p4 (P0K ka)<=scale n) by (split;[lia|exact P0n]).
 refine (tk_numbers X (scale n) (p4 (P0K ka)) (p4 (upperP ka)) (X*X) (scale n*scale n) (scale n*T) (Z.of_nat P) (Z.of_nat q1) T (shortE q1 n T) (Z.of_N (qK (n-1))) _
   XB (conj (Nat2Z.is_nonneg P) PX) XX Up (conj N0 Nx) P01 AA AT AU T0 T8 EV _ _ _).
 - clear -Eq Nx N0. lia.
 - unfold shortToken. clear -J1. lia.
 - clear -J1. lia.
Qed.
Theorem marker_trail ka lo ws v g Rt : 6<=v -> Forall (fun m=>6<=m) ws ->
 (Forall (fun m=>lo+2<=m<=64*p4 (PK ka)) (ws++[v])) -> p4 (P0K ka)<=lo ->
 exists hd vs,(hd=Z.to_N (List.hd v ws-2)) /\ length vs=length ws /\ Forall (lin3e707_token.broad ka) (hd::vs) /\
 lin3e9_ret.gapsR (Z.to_N v::leftOf ws) ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf.
Proof.
 intros V6 W6 B Lo.
 assert (E:exists X0 Xs,ws++[v]=X0::Xs /\ X0=List.hd v ws /\ length Xs=length ws).
 { destruct ws as [|x ws];[exists v,(@nil Z);split;[reflexivity|];split;reflexivity|]. exists x,(ws++[v]). split;[reflexivity|]. split;[reflexivity|]. rewrite length_app. cbn [length]. lia. }
 destruct E as (X0 & Xs & E & H0 & Ln).
 assert (B6:Forall (fun m=>6<=m) (ws++[v])) by (apply Forall_app;split;[exact W6|constructor;[exact V6|constructor]]).
 rewrite E in B,B6.
 exists (Z.to_N (X0-2)),(map (fun x=>Z.to_N (x-2)) Xs). split;[rewrite H0;reflexivity|]. split;[rewrite length_map;exact Ln|]. split.
 { change (Z.to_N (X0-2)::map (fun x=>Z.to_N (x-2)) Xs) with (map (fun x=>Z.to_N (x-2)) (X0::Xs)). apply Forall_map.
   revert B B6. generalize (X0::Xs). intros L B B6. rewrite Forall_forall in *. intros x I. specialize (B x I). specialize (B6 x I). cbv beta in *.
   unfold lin3e707_token.broad. rewrite Z2N.id by lia. lia. }
 assert (Er:Z.to_N v::leftOf ws=rev (map Z.to_N (X0::Xs))) by (rewrite <-E,map_app,rev_app_distr;reflexivity).
 assert (X6:6<=X0) by (inversion B6;assumption).
 assert (Em:map (fun x=>(Z.to_N x-2)%N) Xs=map (fun x=>Z.to_N (x-2)) Xs).
 { inversion B6 as [|? ? _ B7];subst. apply map_ext_in. intros x I. rewrite Forall_forall in B7. specialize (B7 x I). cbv beta in B7. lia. }
 rewrite Er. cbn [map]. rewrite lin3e9_ret.gapsR_trail,trailRuns_den,trailR_app,trailR_one,map_map,Em.
 replace (Z.to_N X0-2)%N with (Z.to_N (X0-2)) by lia. reflexivity.
Qed.
End lin3xu9_price.

Module lin3xu9_visit.
(* The cascade visit with its sizes, over any residue: lin3xu9_cast.visitBG / visitHG plus the ranges of the markers, of the value and of the number of markers left. endSizes P lo hi ws n T v collects them for lin3xu9_price.marker_trail. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3e775_mark lin3r_rules lin3r_round lin3t_round
 lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit
 lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law
 lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock
 lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3xu9_mark.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Definition endSizes P lo hi ws n T v := (P<=2*n+3)%nat /\ -T<=8*scale P /\ T mod 4=0 /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Lemma low_mod P x : (1<=P)%nat -> lowStart P x mod 4=0.
Proof.
 intro H. unfold lowStart,chargeAt. replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma later_head j q n T v : let '(ws,(_,_,_,w)):=later j q n T v in List.hd w ws=v.
Proof.
 destruct j as [|j];cbn [later];[reflexivity|].
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] w0]. destruct (later j (q-1+(n-u)) u Y w0) as [ws [[[q1 u1] Y1] w1]]. reflexivity.
Qed.
Section Sizes.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Theorem slot_visit P h x a b e j lo hi :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> fam Rq P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 lo<=6*Z.of_N (LpN (P-j))+2 -> lo<=KR P-3*x+6 -> KR P-3*x+6+3*scale P<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v /\ endSizes P lo hi ws n T v /\ KR P-3*x+6<=List.hd v ws.
Proof.
 intros Rg H2 J W Slot Str Lo Lv Hv Hi. pose proof Str as [Top Slope]. pose proof Slot as [E0 C]. pose proof (raise_nonneg j P) as Rn.
 pose proof (visitBG Rq HR P h x a b e j Rg H2 J W Slot Str) as Vis.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_runG Rq HR P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as Run.
 pose proof (W _ (reseed_start P h x)) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a (sixGap P-e))) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a (sixGap P-e)<scale (S (S P))) by (rewrite E,!scaleS;lia).
 pose proof (seek_lowG Rq HR P h _ P Sd ltac:(lia) P O P a b (sixGap P-e) Tr ltac:(lia) ltac:(lia) Cap B (proj1 (proj2 C)) ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F.
 pose proof (seek_edge P (lowStart P x) (KR P-3*x+6) (low_mod P x ltac:(lia))) as Se.
 pose proof (seek_sizeU P (lowStart P x) (KR P-3*x+6) ltac:(lia) (low_mod P x ltac:(lia))) as Sz.
 unfold cascade,priceSeek in *. destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St _]. destruct Se as [Se Sm]. destruct Sz as [_ Sz].
 assert (N0:(h<n0<=P)%nat) by (unfold halted in St;tauto).
 assert (Ed:edge P n0 T0) by (split;[destruct Se as [(A & _)|A];[left;exact A|right;exact A]|apply Sm;lia]).
 pose proof (later_marks Rq HR P h lo hi H2 Hi j P _ n0 T0 v0 (fam_all Rq P h x _ W (reseed_start P h x)) ltac:(lia) St Top Ed Lo ltac:(lia)) as M.
 pose proof (later_head j (P+(P-n0)) n0 T0 v0) as Hh.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last j P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-j) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|]. split;[|rewrite Hh;lia].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
Theorem high_visit P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam Rq P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v /\ endSizes P lo hi ws n T v.
Proof.
 intros H2 J W Slot Str Lo Lv Hi. pose proof Str as [Top Slope]. pose proof (raise_nonneg i (P-1)) as Rn.
 pose proof (visitHG Rq HR P h x a b G i H2 J W Slot Str) as Vis.
 pose proof (cascadeH_runG Rq HR P h x i a b G H2 W J Top Slot) as Run.
 destruct Slot as (G6 & Ha & Ng & E & U). pose proof Top as Top1. cbn [raise] in Top1.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 pose proof (W _ Rs) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ (proj1 Sd) (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (proj1 (proj1 Sd)) as Size.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Ed:edge P P s) by (split;[left;reflexivity|apply mod4_add;[exact (low_mod P x ltac:(lia))|apply scale_mod;lia]]).
 pose proof (later_marks Rq HR P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all Rq P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by lia;exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Vis,Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-S i) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
End Sizes.
End lin3xu9_visit.

Module lin3xv7_num.
(* The numbers of the ladder lin3xu2_core.cascade at any rung j. A rung is a strip j of lin3xu2_core (15 A between (512 - 160/4^j) X and (512 - 40/4^j)
   X). Its last state is the strip-0 state of the lowered price lowered P j x, so the numbers of lin3xu3_num apply to it:
   cost_half : every register size the walk meets costs at most 4^(P/2);
   shortE_strip: the value of the short child does not depend on the rung;
   rung_token : the last gap, residue 0 mod 4, at least X;
   rung_rest : the room behind the word grows with the rung: if the rest of the fee holds the word of rung 0 it holds the word of rung j. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3e775_mark lin3r_rules lin3r_round lin3t_round
 lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit
 lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law
 lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock
 lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3e777_child lin3xu9_mark lin3xu3_num.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation rN := lin3e105_skel.rN.
Local Opaque KR lin3e111_marg.BQ lin3e93_sweep.p4 LpN cK qK.
Lemma cost_half P q : (512<=P)%nat -> (q<=lin3e714_train.limit P)%nat -> BQ q<=p4 (P/2).
Proof.
 unfold lin3e714_train.limit. intros L Q. set (y:=(P/2)%nat). set (z:=(y/2)%nat).
 assert (Dv:(P<=4*z+3 /\ 128<=z)%nat).
 { pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(clear;lia)). pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.mod_upper_bound y 2 ltac:(lia)). unfold z,y in *. lia. }
 pose proof (lin3e123_tg.pow4_grow z ltac:(lia)) as A. change (2^43) with 8796093022208 in A.
 pose proof (lin3e707_cost.half_square y) as D. fold z in D. cbv zeta in D.
 pose proof (lin3e123_tg.BQ_poly q) as F.
 assert (N:Z.of_nat q+2<=400*(Z.of_nat z+2)^2).
 { assert (T:(4*P+16+1<=20*(z+2))%nat) by (clear - Dv L z;lia). rewrite Nat.pow_2_r in Q. apply Nat2Z.inj_le in Q. rewrite Nat2Z.inj_mul in Q.
   assert (S1:(Z.of_nat (4*P+16)+1)^2<=(20*(Z.of_nat z+2))^2) by (apply Z.pow_le_mono_l;lia). clear A D F. set (w:=Z.of_nat (4*P+16)) in *. (clear - Dv L Q S1 T w z; lia). }
 assert (B:(Z.of_nat q+2)^4<=(400*(Z.of_nat z+2)^2)^4) by (apply Z.pow_le_mono_l;lia).
 assert (C:0<=(Z.of_nat z+2)^4) by (apply Z.pow_nonneg;lia).
 assert (Sq:(8796093022208*(Z.of_nat z+2)^4)*(8796093022208*(Z.of_nat z+2)^4)<=2*p4 z*(2*p4 z)) by (apply Z.mul_le_mono_nonneg;(first [clear - A Dv N y z; lia | clear - Dv N y z; lia | clear - A z; lia | lia])).
 replace ((400*(Z.of_nat z+2)^2)^4) with (25600000000*((Z.of_nat z+2)^4*(Z.of_nat z+2)^4)) in B by ring.
 replace (2*p4 z*(2*p4 z)) with (4*(p4 z*p4 z)) in Sq by ring. rewrite Z.mul_shuffle0 in Sq. lia.
Qed.
Lemma shortE_down q n T : (2<=q+n)%nat -> shortE q n T=shortE (S q) n T.
Proof.
 intro H. pose proof (token_down q n T H) as K. unfold shortToken in K. lia.
Qed.
Theorem shortE_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortE (P-j+(P-n)) n T=shortE (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|]. rewrite <-IH by lia. rewrite shortE_down by lia. f_equal. lia.
Qed.
(* the lowered price is in the band of rung 0 *)
Lemma lowered_band P j x : (j<P)%nat -> x mod 4=3 -> onStrip P j x ->
 let y:=lowered P j x in y mod 4=3 /\ 352*scale P<15*chargeAt P y /\ switchBand P y /\ 3*x=3*y+2*scale (S P)-2*scale (S P-j).
Proof.
 intros J M (Lo & Hi) y. pose proof (lowered_seed P j x) as E. fold y in E. pose proof (raise_closed j P ltac:(lia)) as R. pose proof (scale_pos P) as X0.
 rewrite (raise_last j P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (scale_mono (S (P-j)) (S P) ltac:(lia)) as Mn. rewrite (scaleS P) in Mn. unfold switchBand,lowStart in *.
 assert (R4:4*(x-y)=raise P j).
 { unfold chargeAt in E. lia. }
 assert (Md:raise P j mod 16=0).
 { assert (Q:exists c,scale (S P)=16*c /\ exists e,scale (S P-j)=16*e).
   { destruct (scale_div 2 (S P) ltac:(lia)) as [c C]. destruct (scale_div 2 (S P-j) ltac:(lia)) as [e W]. change (scale 2) with 16 in C,W. exists c. split;[lia|]. exists e. lia. }
   destruct Q as (c & C & e & W). rewrite C,W in R. pose proof (Z.div_mod (raise P j) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (raise P j) 16 ltac:(lia)). lia. }
 split;[pose proof (Z.div_mod (raise P j) 16 ltac:(lia));lia|]. split;[lia|]. split;[lia|]. lia.
Qed.
Lemma lowered_stop P j x n T ws q v : (1<=P)%nat -> (j<P)%nat -> x mod 4=3 -> onStrip P j x -> fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 stopAt P n T.
Proof.
 intros P1 J M On (_ & _ & _ & N & _ & Ng & Sk) Nl. destruct (lowered_band P j x J M On) as (_ & Lo & Hi & _). set (y:=lowered P j x) in *.
 assert (M4:lowStart P y mod 4=0) by (exact (lin3xu9_visit.low_mod P y P1)).
 pose proof (seek_edge P (lowStart P y) (KR P-3*y+6) M4) as Se. unfold priceSeek in Sk. destruct (seek P (lowStart P y) (KR P-3*y+6)) as [[u Y] w]. cbn [fst] in Sk. injection Sk as En Et. subst u Y.
 unfold marginSize in Ng. pose proof (scale_pos n) as N0. split;[(clear - N;lia)|]. split;[exact Nl|]. split;[(clear - M4 N Ng Se y; lia)|].
 destruct Se as [[(E1 & E2)|B] _].
 - subst n. rewrite E2. unfold switchBand in Hi. unfold lowStart. lia.
 - rewrite scaleS in B. lia.
Qed.
Theorem rung_token P j x n T ws q v : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> (j<P)%nat -> 0<=lowered P j x -> x mod 4=3 -> onStrip P j x ->
 fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 (rN (Z.to_N (shortToken q n T-2))=0%nat /\ p4 P<=Z.of_N (Z.to_N (shortToken q n T-2))<=64*p4 (Pnx P)) /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0.
Proof.
 intros R Ch M4 J Y0 X3 On F Nl. pose proof (proj1 R) as Big. pose proof (lowered_stop P j x n T ws q v ltac:(lia) J X3 On F Nl) as St.
 destruct (lowered_band P j x J X3 On) as (Y3 & Lo & Hi & _). destruct F as (_ & _ & _ & N & Q & _ & Sk). set (y:=lowered P j x) in *.
 destruct (priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (back_marks P y n T w R Ch M4 Y3 Y0 Lo Hi E St) as ((_ & Mk) & Cb & C4 & _).
 replace q with (P-j+(P-n))%nat by lia. rewrite (token_strip P n T j ltac:((clear - N; lia)) ltac:((clear - J; lia)) ltac:((clear - Big; lia))). exact (conj Mk (conj Cb C4)).
Qed.
(* the room behind the word of size p *)
Definition roomAt P p (g1:N) (r:nat) : Prop := (bnE p<=g1)%N /\ rN (g1-bnE p)=r /\ p4 P<=Z.of_N (g1-bnE p)<=64*p4 (Pnx P).
Definition restRung (g:N) q n T : N := Z.to_N (Z.of_N g-4-shortCost q n T).
Theorem rung_rest P j n T g r : (2<=P)%nat -> (j<P)%nat -> (1<=n<=P)%nat -> (r<4)%nat -> Z.of_N g<=64*p4 (Pnx P) -> 0<=shortCost (P+(P-n)) n T ->
 roomAt P (2*P+2) (restRung g (P+(P-n)) n T) r -> roomAt P (2*P+2-j) (restRung g (P-j+(P-n)) n T) r.
Proof.
 intros P2 J N R4 Up C0 (A & B & C). unfold restRung in *.
 destruct (lin3xu9_price.cost_sum (P+(P-n)) n T ltac:(lia)) as (_ & (E0 & E0u) & _ & S0). replace (P+(P-n)+n+2)%nat with (2*P+2)%nat in S0 by lia.
 destruct (lin3xu9_price.cost_sum (P-j+(P-n)) n T ltac:(lia)) as (_ & (E1 & E2) & _ & S1). replace (P-j+(P-n)+n+2)%nat with (2*P+2-j)%nat in S1,E2 by lia.
 rewrite (shortE_strip P n T j ltac:(lia) ltac:(lia) P2) in *.
 pose proof (label_mono (2*P+2-j) (2*P+2) ltac:(lia)) as Lm.
 set (c0:=shortCost (P+(P-n)) n T) in *. set (c1:=shortCost (P-j+(P-n)) n T) in *. set (e:=shortE (P+(P-n)) n T) in *.
 set (l0:=Z.of_N (LpN (2*P+2))) in *. set (l1:=Z.of_N (LpN (2*P+2-j))) in *. pose proof (N2Z.is_nonneg (LpN (2*P+2-j))) as Ln. fold l1 in Ln.
 assert (P0:0<p4 P) by (rewrite lin3e93_sweep.p4_eq;apply Z.pow_pos_nonneg;lia).
 apply N2Z.inj_le in A.
 assert (G0:Z.of_N (Z.to_N (Z.of_N g-4-c0))=Z.of_N g-4-c0) by lia. rewrite N2Z.inj_sub in C by lia. rewrite G0 in *.
 assert (G1:Z.of_N g-4-c1-Z.of_N (bnE (2*P+2-j))=Z.of_N g-4-c0-Z.of_N (bnE (2*P+2))+8*(l0-l1)) by lia.
 assert (H1:Z.of_N (Z.to_N (Z.of_N g-4-c1))=Z.of_N g-4-c1) by lia.
 assert (A1:(bnE (2*P+2-j)<=Z.to_N (Z.of_N g-4-c1))%N) by (apply N2Z.inj_le;rewrite H1;(clear - A C G0 H1 J Lm P0 P2 S0 S1 c0 c1 e l0 l1;lia)).
 split;[exact A1|]. rewrite (N2Z.inj_sub _ _ A1),H1,G1.
 assert (Le0:(bnE (2*P+2)<=Z.to_N (Z.of_N g-4-c0))%N) by (apply N2Z.inj_le;lia).
 split.
 - apply (rN_of _ r R4). apply (rN_of _ r R4) in B. rewrite (N2Z.inj_sub _ _ Le0),G0 in B. rewrite (N2Z.inj_sub _ _ A1),H1,G1,<-B.
   replace (8*(l0-l1)) with (2*(l0-l1)*4) by ring. apply Z.mod_add. lia.
 - pose proof (N2Z.is_nonneg (bnE (2*P+2-j))) as Bn. pose proof (LpN_lin (2*P+2-j)) as Ll. fold l1 in Ll.
   assert (0<=e+8*l1+8) by (clear - C0 E0u J Ll N P2 c0 e l1;lia). clear - A1 Bn C C0 E0u G0 H H1 J Ll Lm N P2 S0 S1 Up c0 c1 e l0 l1;lia.
Qed.
End lin3xv7_num.

Module lin3xv9_deep.
(* The cascade below the limit 512 X.  When 15 A > 512 X no strip holds the register: after any number of drops it falls as a whole train of its own size (lin3xu2_core.placeH, `fellAll`).
   deepFall P x : after P/2 drops the value lies below the cost of the train by at least 4^(P/2).  deep_numbers: every marker, the last gap and the size of the older train as the next pass asks. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3e775_mark lin3r_rules lin3r_round lin3t_round
 lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit
 lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law
 lin3e108_end lin3d27_death lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock
 lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock
 lin3e777_path lin3e777_bill lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Local Notation half P := (P/2)%nat.
Definition deepFall P x : Prop := let '(_,(q,_,T,_)):=cascadeH P (half P-1) x in T+8*Z.of_N (LpN q)+6+scale (half P)<=0.
Theorem deep_marks P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ edge P n T /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Proof.
 intros H2 J W Slot Hi0 Lo Lv Hi. pose proof (raise_nonneg i (P-1)) as Rn.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_runG good res_good P h x i a b G H2 W J Top Slot) as Run.
 destruct Slot as (G6 & Ha & Ng & E & U). pose proof Top as Top1. cbn [raise] in Top1.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 pose proof (W _ Rs) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ (proj1 Sd) (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (proj1 (proj1 Sd)) as Size.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Ed:edge P P s) by (split;[left;reflexivity|apply mod4_add;[exact (low_mod P x ltac:(lia))|apply scale_mod;lia]]).
 pose proof (later_marks good res_good P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all good P h x _ W Rs) ltac:(clear - H2 J Size;lia) St ltac:(unfold s;(clear - Top1;lia)) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by (clear - H2 J Size;lia);exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Run as (St2 & _ & F & _). destruct M as (M1 & M2 & M3).
 split;[exact F|]. split;[exact St2|]. split;[exact M3|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
Theorem deep_numbers P h x a b G : RegSz P -> (P mod 4=0)%nat -> (2<=h)%nat -> (h+half P<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x -> 0<=x<=9*scale P -> deepFall P x ->
 let '(ws,(q,n,T,v)):=cascadeH P (half P-1) x in
 length (sixLabel P::ws)=half P /\ (half P+1<=n<=P)%nat /\ (q+n=P+half P)%nat /\ Forall (fun m=>scale (half P)+2<=m<=64*(scale P*scale P)) (ws++[v]) /\
 scale (half P)<= -T-8*Z.of_N (LpN q)-6<=64*(scale P*scale P) /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2 /\ fellAll q T.
Proof.
 intros R M4 H2 J W Sl Hi X0 Deep.
 pose proof (KR_R P R) as KE. pose proof (AP_R P R) as AE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (Nat.div_mod P 4 ltac:(lia)) as D4. pose proof (Nat.div_mod P 2 ltac:(clear;lia)) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 assert (E2:P=(half P+half P)%nat) by (clear - D4 D2 B2 M4;lia).
 assert (SS:scale P=scale (half P)*scale (half P)) by (rewrite E2 at 1;apply scale_add).
 assert (XX:1000000*scale P<=scale P*scale P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (scale_pos (half P)) as H0. pose proof (scale_mono (half P) P ltac:(lia)) as Hf.
 pose proof (LpN_Z (half P)) as Lh. fold (scale (S (half P))) in Lh. rewrite scaleS in Lh.
 pose proof (deep_marks P h x a b G (half P-1) (scale (half P)+2) (64*(scale P*scale P)) H2 ltac:(clear - D4 E2 J M4 P0;lia) W Sl Hi ltac:(replace (P-S (half P-1))%nat with (half P) by (clear - D4 E2 M4 P0;lia);(clear - H0 Lh;lia)) ltac:(clear - Bg D4 E2 H2 Hf J KE LA Lh M4 NA P0 SS X0 XX;lia) ltac:(clear - Bg LA Lh SS XX;lia)) as V.
 unfold deepFall in Deep. destruct (cascadeH P (half P-1) x) as [ws [[[q n] T] v]]. destruct V as (F & St & (Ed & T4) & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (half P-1)) with (half P) in * by (clear - D4 E2 M4 P0 Q;lia). assert (Qe:(q+n=P+half P)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq. pose proof (scale_pos q) as Q0. pose proof (scale_pos n) as N0.
 assert (Nl:(half P+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (half P+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[lia|]. split;[exact Qe|]. split;[exact All|]. split;[split;[(clear - Deep;lia)|]|split].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by lia. change (scale 0) with 1 in Tr. pose proof (raise_nonneg (half P) P) as Rn. unfold lowStart,chargeAt in Tr. clear - Bg D4 E2 LA Len Lh Lq M4 NA P0 Q Qe Rn SS T4 Tr X0 XX;lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(lia)). clear - Bg D4 E2 Ed H LA Lh Lq M4 P0 Q Qe SS T4 XX;lia.
 - assert (Z4:exists c,T=4*c) by (exists (T/4);pose proof (Z.div_mod T 4 ltac:(clear;lia));(clear - D4 E2 M4 P0 Q Qe T4;lia)). destruct Z4 as (c & ->).
   replace (-(4*c)-8*Z.of_N (LpN q)-6) with (2+(-c-2*Z.of_N (LpN q)-2)*4) by ring. rewrite Z.mod_add by lia. reflexivity.
 - unfold fellAll. clear - D4 Deep E2 H0 LA Lh Lq M4 P0 Q Qe SS T4;lia.
Qed.
End lin3xv9_deep.

Module lin3zg_restnum.
(* The fee's rest in closed form, for any prices b, c, x: with X = 4^P, A = 12P+16+4x, 24 X < A and 15 A <= 472 X it is rf P b c x > 0. *)
Import lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
Local Notation scale := lin3e774_residue.scale.
Definition rf (P:nat) (b c x:Z) : Z := let X:=4^Z.of_nat P in 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_num P b c x : lin3e42_fast.RegA P -> 0<=b -> 0<=c -> 0<=x -> 24*4^Z.of_nat P<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*4^Z.of_nat P ->
 Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)=rf P b c x /\ 0<rf P b c x.
Proof.
 intros RA B0 C0 X0 Lo Hi. pose proof (proj1 RA) as Rg. pose proof (proj1 (proj2 RA)) as Ch. set (X:=4^Z.of_nat P) in *.
 pose proof (lin3e38_sz.KR_R P Rg) as KE. pose proof (lin3e38_sz.UK_R P Rg) as UE. pose proof (lin3e38_sz.Cw_R P Rg) as CwE.
 pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e39_sz.OGPE_R P Rg) as OP.
 pose proof (lin3xu3_num.need_form P Rg Ch) as Nd. pose proof (lin3e722_cap.og_full P RA) as OG. cbv zeta in OG.
 pose proof (proj1 Rg) as Big.
 assert (Xp:0<X) by (apply Z.pow_pos_nonneg;(clear - Big;lia)).
 assert (Sc:scale P=X) by reflexivity.
 assert (S1:scale (S P)=4*X) by (unfold scale,X;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
 assert (E2:16*4^Z.of_nat (P+P-2)=X*X) by (unfold X;replace (Z.of_nat (P+P-2)) with (Z.of_nat P+Z.of_nat P-2) by (clear - Big;lia);rewrite <-Z.pow_add_r by (clear - Big;lia);
   replace (Z.of_nat P+Z.of_nat P) with (2+(Z.of_nat P+Z.of_nat P-2)) at 2 by ring;rewrite Z.pow_add_r by (clear - Big;lia);reflexivity).
 assert (E3:4*4^Z.of_nat (2*S P-3)=X*X) by (unfold X;replace (Z.of_nat (2*S P-3)) with (Z.of_nat P+Z.of_nat P-1) by (clear - Big E2 Nd Sc X;lia);rewrite <-Z.pow_add_r by (clear - Big;lia);
   replace (Z.of_nat P+Z.of_nat P) with (1+(Z.of_nat P+Z.of_nat P-1)) at 2 by ring;rewrite Z.pow_add_r by (clear - Big E2 Nd Sc X;lia);reflexivity).
 destruct (lin3xu9_price.cost_sum P P (lin3e775_seed.lowStart P x) ltac:(lia)) as (_ & _ & _ & Cs).
 replace (P+P+2)%nat with (2*P+2)%nat in Cs by (clear;lia).
 assert (X5:1000<=X) by (pose proof (Z.pow_le_mono_r 4 5 (Z.of_nat P) ltac:(lia) ltac:(lia));unfold X;lia).
 assert (XX:1000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 split.
 { unfold lin3e271_full.train_cost,gz. fold X.
   assert (G0:0<=(128*X+1)*b+OGc (S P) (KR P) true) by (assert (0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;(clear - B0 Cs E2 E3 Nd Sc X X5;lia));assert (0<=X*X) by (apply Z.mul_nonneg_nonneg;(clear - X Xp;lia));(clear - Cs E2 E3 H Nd OG Sc X X5;lia)). rewrite (Z2N.id _ G0).
   unfold lin3e775_walk.shortCost,lin3e775_walk.shortE in *. unfold lin3e775_bill.evenValue,lin3e775_bill.afterValue in *.
   unfold PEc in OP. rewrite CwE,KE in OP. replace (S P-1)%nat with P in OP by (clear - Big;lia).
   unfold lin3e227_upper.tollL. rewrite UE,KE. cbn [hdd Z.of_nat] in *. rewrite KE in G0,OG.
   assert (XL:3*(X*Z.of_N (LpN P))=4*(X*X)-X) by (replace (3*(X*Z.of_N (LpN P))) with (X*(3*Z.of_N (LpN P))) by ring;rewrite LA;unfold X;ring).
   assert (L2:3*Z.of_N (LpN (2*P+2))=64*(X*X)-1).
   { pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P)) in E by lia.
     rewrite !Z.pow_add_r in E by (clear - Big Sc X X5;lia). change (4^3) with 64 in E. fold X in E. clear - E X;lia. }
   assert (B0':0<=(128*X+1)*b) by (apply Z.mul_nonneg_nonneg;(clear - B0 Big Sc X X5;lia)).
   rewrite Z2N.id by (clear - B0' Big C0 Cs E2 E3 L2 LA Nd OG OP Sc X X5 XL XX;lia). rewrite S1 in *. rewrite Sc in Nd. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale in *. fold X in OP,Cs,Nd,LA|-*.
   unfold rf. cbv zeta. fold X. clear - OP Cs E2 E3 XL L2 Nd LA. lia. }
 assert (Xb:0<=X*b) by (apply Z.mul_nonneg_nonneg;lia).
 assert (Xx:X*(60*x)<=X*(472*X)) by (apply Z.mul_le_mono_nonneg_l;(clear - Big Cs E3 Hi LA Nd Sc X Xp;lia)).
 unfold rf. cbv zeta. fold X. clear - XX Xb Xx B0 C0 X0. lia.
Qed.
End lin3zg_restnum.

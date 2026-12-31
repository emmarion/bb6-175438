(* 19 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e112_to_e216_room e136_to_e608_balance e137_to_e293_walk e17_to_e54_endl
 e221_to_e308_gate e227_to_e373_lift e22_to_e57_ev e237_to_xx0_contact e27_to_e38_up e33_to_e108_tow e37_to_e127_toti e38_to_e38_fin
 e39_to_e311_floor e39_to_w48_pow e488_to_e607_rise e494_to_h10_route e495_to_e498_short e516_to_e581_gate e53_to_e231_rear e83_to_e105_model
 e89_to_e493_accept e89_to_e701_range e9_to_e16_pi r_to_t_count.
From L3 Require lin3e134_tok lin3e27_geo lin3e476_step lin3e93_sweep lin3e9_inv lin3r_round lin3r_rules.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e491_instances.
Import lin3e476_step lin3e25_body.
Local Open Scope Z_scope. Local Open Scope nat_scope.
(* It is finite and begins with a marker, however it was left. *)
Lemma right_marker k v : exists X,Fin X /\ right_at k v=lin3c3_marker.mk6 *> X.
Proof.
 destruct k.
 2:{ exists ([S1] *> lin3r_round.rs (lin3r_round.T1::lin3e51_wakef.fzr (S v)) ([S1] *> 0inf)). split;[|reflexivity].
   apply Fin_app. rewrite lin3b1_jump.rs_flat. exact (Fin_app _ _ (Fin_app [S1] _ (Fin_den []))). }
 all:eexists;split;[|exact (lin3d25_train.train_S _ _ _ _)];exact (Fin_open _ _ _ _ (Fin_den [])).
Qed.
Lemma right_finite k v : Fin (right_at k v).
Proof. destruct (right_marker k v) as (X & F & ->). exact (Fin_app _ _ F). Qed.
End lin3e491_instances.

Module lin3e610_shift.
Import lin3r_rules lin3e20_zone lin3e223_place lin3e224_rear lin3e526_path lin3e368_origin lin3h05_origin lin3h07_shift lin3e93_sweep lin3e228_loop.
Local Open Scope nat_scope.
Theorem shift_roomO o m Q s x Rt z :
 let ka:=S m+2 in let b:=indexO o Q+8 in let u:=S (S (countO o Q)) in
 roomAtO o m Q -> carryData ka b u s x ->
 exists dst, lin3e13_turn.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (bigToken s x-2)) *> denZ (upperP ka) z Rt) -[tm]->+ dst /\
 freeAtO o m Rt (S Q) z dst.
Proof.
 intros ka b u M C. refine (shift_budgetO o m Q s x Rt z _ C).
 destruct (lt_dec Q (first_dateO o ka)) as [Early|Late].
 - left. unfold first_dateO in Early.
   pose proof (Nat.Div0.mul_div_le (2*origin o+(ka-4)) 8). destruct o;cbn [origin] in *;lia.
 - right. assert (L:first_dateO o ka<=Q) by lia.
   pose proof (conj (current_rangeO o ka Q L) (conj (le_n 2) M)) as W.
   pose proof (room_list o m Q M) as Count.
   pose proof (window_checks ka (indexO o Q) (countO o Q) 2 ltac:(unfold ka;lia) W) as Ch.
   pose proof (Ch 1 ltac:(lia)) as A.
   replace (countO o Q+2*1) with u in A by (unfold u;lia).
   exact (conj (conj Count (lin3e223_cycle.gates_full _ _ _ (Ch 2 ltac:(lia)))) A).
Qed.
Lemma token_height p y : (p4 (S p)<=Z.of_nat y)%Z -> 2<=y.
Proof. rewrite fourS. pose proof (four_pos p). lia. Qed.

End lin3e610_shift.

Module lin3e525_relay.
Import lin3e30_carry lin3r_rules lin3e223_place lin3h05_origin lin3e224_rear lin3e20_asc lin3e20_zone lin3e103_asc lin3e526_path lin3e610_shift.
Local Open Scope nat_scope.
Lemma walk_out o m R Q z c T post :
 let k:=S m+2 in freeAtO o m R Q z c -> (forall X G, AscW (upperP k) X (atDateO o k Q) G z R (Z.to_N X) post T) ->
 exists s x, carryData k (indexO o Q+8) (S (S (countO o Q))) s x /\
 c -[tm]->+ lin3e13_turn.ready (freeLeftO o m Q) ([S0]^^(N.to_nat (bigToken s x-2)) *> denZ (upperP k) post T).
Proof.
 intros k H W. destruct (open_upO _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W. destruct (W (freeLeftO o m Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 pose proof (progress_evstep_trans _ _ _ _ Run (walk_ready _ _ _ _ Ge B)) as Go. rewrite Gap in Go. exists s,x. exact (conj C Go).
Qed.
Theorem free_stepO o m R Q z z' c :
 let ka:=S m+2 in roomAtO o m Q ->
 freeAtO o m R Q z c ->
 (forall X, AscV (upperP ka) X (atDateO o ka Q) z (Z.to_N X) z') ->
 exists dst, c -[tm]->+ dst /\ freeAtO o m R (S Q) z' dst.
Proof.
 intros ka M H T.
 destruct (walk_out o m R Q z c R z' H (fun X G=>ascV_W _ _ _ _ _ _ (T X) G R)) as (s & x & C & Run).
 destruct (shift_roomO o m Q s x R z' M C) as (dst & Move & F). exists dst. exact (conj (progress_trans _ _ _ _ Run Move) F).
Qed.
End lin3e525_relay.

Module lin3e526_join.
Import lin3e529_install lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e224_rear lin3e526_path
 lin3e223_place lin3e610_shift lin3h05_origin.
Local Open Scope nat_scope.
(* What a register leaves behind when it has paid v at the far side: the
   marker that begins the far side is gone, or v+1 digits stand before it. *)
Definition exitForm l v r dst :=
 (exists tail, r=mk6 *> tail /\ dst=lin3t_round.CHr l [2;v+2] [Tp] tail) \/
 dst=lin3t_round.CHr l [] (repeat Tp (S v)) r.
Lemma exit_ready l v r dst : exitForm l v r dst -> dst -[tm]->* lin3e13_turn.ready l ([S0]^^v *> r).
Proof.
 intros [(tail & -> & ->)| ->];[|rewrite lin3e13_turn.ready_zeros;apply evstep_refl].
 replace v with (v+2-2) at 2 by lia. exact (lin3s3_ret.walk_return [2;v+2] l tail ltac:(repeat constructor;lia)).
Qed.
Theorem shift_exit o m Q s x Bs v Rt z c :
 let ka:=S m+2 in
 roomAtO o m Q -> carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> ge2 Bs ->
 exitForm (ls (freeLeftO o m Q) (btoks Bs)) v (den Rt 0inf) c ->
 gapsR Bs ([S0]^^v *> den Rt 0inf)=[S0]^^(N.to_nat (bigToken s x-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst, c -[tm]->+ dst /\ freeAtO o m Rt (S Q) z dst.
Proof.
 intros ka Room Data Ge Exit Gap. destruct (shift_roomO o m Q s x Rt z Room Data) as (dst & Move & F).
 pose proof (evstep_trans _ _ _ _ (exit_ready _ _ _ _ Exit) (lin3e13_turn.walk_labels _ _ _ Ge)) as Back. rewrite Gap in Back.
 exists dst. exact (conj (evstep_progress_trans _ _ _ _ Back Move) F).
Qed.
(* Every visit that goes beyond the rows: the stop sees only the register, and
   whatever it pays there returns through all rows to the next date. *)
Theorem visit_exit o m Q z Rt c Hold next (Out:list run->nat->Prop) :
 let k:=S m+2 in
 roomAtO o m Q -> leads (upperP k) (atDateO o k Q) z Rt Hold next -> freeAtO o m Rt Q z c ->
 (forall l src,Hold l src -> exists R v dst,Out R v /\ src -[tm]->* dst /\ exitForm l v (den R 0inf) dst) ->
 exists R v dst,Out R v /\ c -[tm]->+ dst /\ freeAtO o m R (S Q) (next v) dst.
Proof.
 intros k Room Lead Free Pay.
 destruct (open_upO _ _ _ _ _ _ Free) as (s & x & Y & Data & A & B & ->).
 destruct (Lead s x Y (freeLeftO o m Q) A B) as (src & Bs & Walk & Ge & Stop & Gap).
 destruct (Pay _ _ Stop) as (R & v & out & Fits & Run & Exit).
 destruct (shift_exit o m Q s x Bs v R _ out Room Data Ge Exit (Gap v R)) as (dst & Move & End).
 exists R,v,dst. split;[exact Fits|]. split;[|exact End].
 exact (evstep_progress_trans _ _ _ _ Walk (evstep_progress_trans _ _ _ _ Run Move)).
Qed.
End lin3e526_join.

Module lin3e532_budget.
Import lin3e203_ret lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque p4.
Definition creditAt i z f := (3*p4 i-2*power z<=Z.of_nat f)%Z.
Lemma growth z w : z<w -> (4*power z<=power w)%Z.
Proof.
 intro H. unfold power. rewrite <-!p4_eq,<-fourS. apply compare_p4. lia.
Qed.
Theorem spend i z w f :
 z<w -> w+3<=i -> creditAt i z f ->
 (2*power w<=Z.of_nat f)%Z /\
 forall g, (Z.of_nat f-power w<=Z.of_nat g)%Z -> creditAt i w g.
Proof.
 intros L A C. unfold creditAt in *.
 pose proof (growth _ _ L). pose proof (four_pos (z+3)).
 pose proof (compare_p4 _ _ A). unfold power in *. rewrite <-!p4_eq in *. split;[lia|intros;lia].
Qed.
End lin3e532_budget.

Module lin3e602_drive.
Import lin3b2_rle lin3e532_budget lin3d25_train lin3d28_dd.
Local Open Scope nat_scope.
(* The account of a level, for both origins. Some gap g is left behind the
   register, at most the first gap, and it still pays for the visits up to the
   height i. Rear gives the word there: Rear true after a contact, Rear false
   after a turn at the last row. *)
Definition kept i top (Rear:bool->nat->nat->side) (a:bool) h R :=
 exists g,g<=top /\ creditAt i h g /\ Rear a h g=den R 0inf.
Definition trainRear r (db:bool) p f := train (if db then Short else Wide) p f r.
End lin3e602_drive.

Module lin3e544_head.
Import lin3e34_tr lin3e9_unit lin3e525_tick.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque KR.
Definition solid P := Forall (fun x=>(32*Z.of_nat P+30<=KR P+4-3*x)%Z).
Lemma short_solid P lo r rs :
 lin3e525_tick.shortScan P lo r rs -> solid P (newL P r rs).
Proof.
 intros (Reg & _ & _ & C). pose proof (proj2 (proj2 (lin3e40_lvg.wide_bounds _ Reg))) as Gap.
 eapply Forall_impl;[|exact C]. cbv beta. intros. lia.
Qed.
End lin3e544_head.

Module lin3e547_amount.
Import lin3e309_factors lin3e83_law lin3e224_class lin3e224_guard lin3e92_inv lin3h17_e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma root_units ka : root_power ka=2^32*base_power ka^16.
Proof. unfold root_power. rewrite raised_power,base_four. ring. Qed.
Lemma start_band ka : (3<=ka)%nat ->
 let y:=Yq ka 12 3 in let x:=base_power ka in
 cL20*4096*y*x^16<=startMass false ka*x<=cM10*cT10*4096*y*x^16.
Proof.
 intros K y x. assert (E:expOK 12 3) by (unfold expOK;lia).
 assert (P:0<y) by (apply lin3e92_inv.Yq_pos;auto;lia).
 assert (X:0<x) by (unfold x,base_power;apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (S:startMass false ka=priceGain ka*y).
 { change (startMass false ka) with (lin3e27_geo.vL lin3e27_geo.lam2 (lin3e38_k2.kap2K ka) (lin3e227_relay.balanceAt ka 12 1)). unfold priceGain,y,lin3e227_relay.balanceAt. change (2+1)%nat with 3%nat.
   rewrite factor_balance,(vv_tok ka ltac:(lia) 12 3 E). ring. }
 rewrite S. pose proof (gain_bounds ka ltac:(lia)) as B. fold x in B.
 replace (cL20*4096*y*x^16) with (cL20*4096*x^15*(y*x)) by ring.
 replace (cM10*cT10*4096*y*x^16) with (cM10*cT10*4096*x^15*(y*x)) by ring.
 rewrite <-(Z.mul_assoc (priceGain ka) y x). split;apply Z.mul_le_mono_nonneg_r;[nia|lia|nia|lia].
Qed.
Lemma firstY ka :
 2^(2*Z.of_nat ka+58)<=Yq ka 12 3<=2^(2*Z.of_nat ka+62).
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow,lin3e134_tok.pow4_2 by lia.
 change (Z.of_nat (3-2)) with 1. change (Z.of_nat 12) with 12.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e547_amount.

Module lin3e547_rate.
Import lin3e27_geo.
Local Open Scope Z_scope.

(* Logarithms in units of 1/32 of a bit. A product adds the two
   intervals, and a power multiplies both ends by its exponent. *)
Definition band x a b := 0<=a<=b /\ 0<=x /\ 2^a<=x^32<=2^b.
Lemma band_mul x a b y c d :
 band x a b -> band y c d -> band (x*y) (a+c) (b+d).
Proof.
 intros ([A B] & X & L & U) ([C D] & Y & M & V).
 split;[clear - A B C D;lia|]. split;[apply Z.mul_nonneg_nonneg;assumption|].
 rewrite Z.pow_mul_l,!Z.pow_add_r by (clear - A B C D;lia).
 split;apply Z.mul_le_mono_nonneg;try assumption;apply Z.pow_nonneg;lia.
Qed.
Lemma band_pow x a b n :
 band x a b -> 0<=n -> band (x^n) (a*n) (b*n).
Proof.
 intros ([A B] & X & L & U) N. split;[nia|]. split;[apply Z.pow_nonneg;lia|].
 rewrite <-Z.pow_mul_r,(Z.mul_comm n 32),!Z.pow_mul_r by lia.
 split;apply Z.pow_le_mono_l;split;try assumption;apply Z.pow_nonneg;lia.
Qed.
(* A plain factor has almost 36 bits and a marked one almost 38: over 32
   dates less than one bit is missing. *)
Lemma plain : band lam2 1151 1152.
Proof. repeat split;vm_compute;discriminate. Qed.
Lemma marked : band (muL lam2) 1215 1216.
Proof. repeat split;vm_compute;discriminate. Qed.
(* An amount s that grows by G is held against the ceiling 2^e*L. The
   ratio of L to s is 2^p up to a factor between 2^a and 2^b. *)
Lemma growth_bits G l h s L p a b e : band G l h -> 0<L -> 0<=a -> 0<=b -> 0<=p+e -> 0<=e -> 0<=p ->
 2^a*L<=s*2^p<=2^b*L ->
 (G*s<=2^e*L -> l+32*a<=32*(p+e)) /\ (2^e*L<=G*s -> 32*(p+e)<=h+32*b).
Proof.
 intros ([A B] & X & Lo & Hi) Pos Na Nb Ne E P [Sa Sb].
 pose proof (Z.pow_nonneg 2 p ltac:(lia)) as N.
 split;intro H;apply (Z.mul_le_mono_nonneg_r _ _ _ N) in H;apply (Z.pow_le_mono_r_iff 2);try lia;
  rewrite Z.pow_add_r,(Z.mul_comm 32),Z.pow_mul_r,(Z.mul_comm 32),Z.pow_mul_r by lia.
 - apply (Z.mul_le_mono_nonneg_l _ _ _ X) in Sa.
   assert (C:G*2^a<=2^(p+e)) by (apply (Z.mul_le_mono_pos_r _ _ _ Pos);rewrite Z.pow_add_r by lia;lia).
   refine (Z.le_trans _ _ _ _ (Z.pow_le_mono_l _ _ 32 (conj (Z.mul_nonneg_nonneg _ _ X (Z.pow_nonneg 2 a ltac:(lia))) C))).
   rewrite Z.pow_mul_l. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg,Z.pow_nonneg;lia|exact Lo].
 - apply (Z.mul_le_mono_nonneg_l _ _ _ X) in Sb.
   assert (C:2^(p+e)<=G*2^b) by (apply (Z.mul_le_mono_pos_r _ _ _ Pos);rewrite Z.pow_add_r by lia;lia).
   refine (Z.le_trans _ _ _ (Z.pow_le_mono_l _ _ 32 (conj (Z.pow_nonneg 2 _ ltac:(lia)) C)) _).
   rewrite Z.pow_mul_l. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg,Z.pow_nonneg;lia|exact Hi].
Qed.
End lin3e547_rate.

Module lin3e547_unit.
Import lin3e309_factors lin3e83_law lin3h17_e546_gate lin3e547_amount.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3h17_e546_gate.startMass.
Lemma initial_ratio ka : (3<=ka)%nat ->
 let X:=root_power ka in let B:=base_power ka in
 0<X /\ 0<B /\ 0<startMass false ka /\
 2^(165+2*Z.of_nat ka)*X<=startMass false ka*B<=2^(170+2*Z.of_nat ka)*X.
Proof.
 intros K X B. assert (U:0<X) by (unfold X,root_power;apply Z.pow_pos_nonneg;lia).
 assert (V:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (start_band ka K) as [L H]. fold B in L,H.
 pose proof (firstY ka) as Y.
 assert (A:2^(165+2*Z.of_nat ka)*2^32<=cL20*4096*Yq ka 12 3 /\
   cM10*cT10*4096*Yq ka 12 3<=2^(170+2*Z.of_nat ka)*2^32).
 { rewrite !Z.pow_add_r in Y |- * by lia. unfold cL20,cLow,cM10,cT10. lia. }
 unfold X in U |- *. rewrite (root_units ka) in U |- *. fold B in U |- *. rewrite !Z.mul_assoc.
 pose proof (Z.pow_pos_nonneg 2 (165+2*Z.of_nat ka) ltac:(lia) ltac:(lia)). nia.
Qed.
End lin3e547_unit.

Module lin3e549_error.
Import lin3e41_tow lin3e288_reserve lin3e42_fast lin3e27_geo lin3e39_link lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_weight.
Local Open Scope Z_scope.
Definition projected d x := factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Definition cycleReady d x G := LvD d /\ RegA (dP d) /\
 payable4 d x /\ payable4 d (nextCore d x) /\ rich (dP d) G.
Local Opaque factor fromRow toRow nextCore.
Lemma ordinary_mass d x G :
 cycleReady d x G -> Z.of_N G=fromRow d x-2 ->
 upMass d (toRow d (nextCore d x) G)=projected d x.
Proof.
 intros (D & R & A & B & T) E.
 apply (pass_mass d x (Z.of_N G)).
 - exact (proj1 (proj2 D)).
 - pose proof (fromRow_exact d x D A). lia.
 - exact (toRow_exact _ _ _ D R B T).
Qed.
Definition sendNext d := scG (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Transparent nextCore.
End lin3e549_error.

Module lin3e549_field.
Import lin3e530_ledger lin3e41_tow lin3e288_reserve lin3e549_fee.
Local Open Scope Z_scope.
Definition cycleCore d := passAt (dlam d) (dkap d).
Definition paidGap d x := (Z.to_N (fromRow d x)-2)%N.
Lemma restored_token d x :
 rich (dP d) (paidGap d x) -> Z.of_N (paidGap d x)=fromRow d x-2.
Proof.
 unfold rich,paidGap. pose proof (lin3e93_sweep.four_pos (dP d)) as B.
 lia.
Qed.
End lin3e549_field.

Module lin3e551_read.
Import lin3e525_tick lin3e34_tr lin3e257_budget lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition visible (z:list lev) : slot :=
 match z with
 | (gs,a,b)::_ => (last gs 0%N,a,b)
 | [] => (0%N,None,None)
 end.
Lemma visible_row P rs G a b t :
 visible (lvOf P (rs,G,a,b)::t)=(G,a,b).
Proof.
 cbn [visible lvOf]. rewrite last_last. reflexivity.
Qed.
Lemma visible_visit P r rs G a b t :
 visible (lvOf P (visitSlot P r rs G a b)::t)=nextSlot P (lastPaid P r rs) (G,a,b).
Proof. unfold visitSlot. destruct (nextSlot _ _ _) as [[H c] e]. apply visible_row. Qed.
End lin3e551_read.

Module lin3e558_quiet.
Import lin3e525_tick lin3e257_budget lin3e551_read lin3e34_tr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid.
Definition pocket P M (v:slot) :=
 let '(G,a,b):=v in lin3e34_tr.GI P M ([],G,a,b).
Definition stocked P M z := pocket P M (visible z).
Lemma read_stock P M rs G a b t :
 stocked P M (lvOf P (rs,G,a,b)::t) <-> lin3e34_tr.GI P M (rs,G,a,b).
Proof. unfold stocked. rewrite visible_row. destruct a,b;reflexivity. Qed.
Lemma give_stock P M s t :
 lin3e34_tr.GI P M s -> stocked P M (lvOf P s::t).
Proof. destruct s as [[[rs G] a] b]. apply read_stock. Qed.
End lin3e558_quiet.

Module lin3e547_bounds.
Import lin3e38_fin lin3e27_geo lin3e38_k2 lin3e504_band lin3h17_e546_gate lin3e309_factors lin3e83_law lin3e547_rate lin3e42_fast lin3e547_unit
 lin3e305_room.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma tiny_pad n : (32<=n)%nat -> 2^20*(12*Z.of_nat n+20)<=4^Z.of_nat n.
Proof.
 intro H. induction H as [|n H IH];[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma ceiling_bounds ka : (3<=ka)%nat ->
 0<=4*kap2K ka<=root_power ka /\
 68317413375*(2^20-1)*root_power ka<=2^22*limitMass ka<2^56*root_power ka.
Proof.
 intro K. destruct (initial_ratio ka K) as (X & V & S & _ & U).
 assert (P:4*2^(170+2*Z.of_nat ka)<=base_power ka).
 { change 4 with (2^2). rewrite <-Z.pow_add_r by lia. unfold base_power.
   apply Z.pow_le_mono_r;[lia|]. pose proof (lin3e92_crossz.pK_big ka). lia. }
 assert (Small:4*startMass false ka<=root_power ka) by nia.
 pose proof (proj1 (proj1 (regA_PL ka 1 ltac:(lia)))) as W.
 change (N.to_nat 976<=lin3e223_place.upperP ka)%nat in W.
 pose proof (tiny_pad (lin3e223_place.upperP ka) ltac:(lia)) as Pad.
 pose proof (kap_all ka 0 ltac:(lia)) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 pose proof (proj1 (due_band ka 0 ltac:(lia))) as T. unfold lo2K in T.
 unfold limitMass,lin3h17_e546_gate.startMass in Small|- *. rewrite lin3h15_e525_plan.due_zero in Small. unfold vL,lam2 in Small|- *. rewrite E.
 unfold D02K,root_power,lin3e223_place.upperP in *. lia.
Qed.
Local Opaque lin3h17_e546_gate.startMass limitMass root_power.
(* At date 0 the price of the root is pK k-2k bits below its limit, less 131
   to 137 bits, and it gains 37 bits a date. For e=0 this is the test of
   the root. *)
Theorem root_bits k Q e : (3<=k)%nat -> 0<=e ->
 (increase Q*startMass false k<=2^e*limitMass k -> 1183*Z.of_nat Q+32*(2*Z.of_nat k+130)<=32*(pK k+e)) /\
 (2^e*limitMass k<=increase Q*startMass false k -> pK k+e<=37*Z.of_nat Q+2*Z.of_nat k+137).
Proof.
 intros K E. destruct (initial_ratio k K) as (X & _ & _ & L & H). destruct (proj2 (ceiling_bounds k K)) as [Lo Hi].
 pose proof (Nat.div_mod Q 2 ltac:(lia)) as M. pose proof (Nat.mod_upper_bound Q 2 ltac:(lia)).
 replace (165+2*Z.of_nat k) with (2*Z.of_nat k+131+34) in L by ring.
 replace (170+2*Z.of_nat k) with (2*Z.of_nat k+137+33) in H by ring.
 rewrite Z.pow_add_r in L,H by lia.
 pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat k+131) ltac:(lia) ltac:(lia)) as A.
 pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat k+137) ltac:(lia) ltac:(lia)) as B.
 pose proof (proj1 (Z.mul_le_mono_pos_l (limitMass k) (2^34*root_power k) _ A) ltac:(lia)).
 pose proof (proj1 (Z.mul_le_mono_pos_l (2^33*root_power k) (limitMass k) _ B) ltac:(lia)).
 destruct (growth_bits (increase Q) _ _ (startMass false k) (limitMass k) (pK k) (2*Z.of_nat k+131) (2*Z.of_nat k+137) e
   (band_mul _ _ _ _ _ _ (band_pow _ _ _ (Z.of_nat (Q/2)) marked ltac:(lia)) (band_pow _ _ _ (Z.of_nat (Q-Q/2)) plain ltac:(lia)))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold pK;lia) E ltac:(unfold pK;lia) ltac:(unfold base_power in *;lia)) as [Paid Over].
 split;intro T;[specialize (Paid T)|specialize (Over T)];lia.
Qed.
End lin3e547_bounds.

Module lin3e641_seed.
Import lin3e39_inst lin3e305_room lin3e83_law lin3e92_crossz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lamT row_scale.
Lemma scale_level k : 1<=k -> (3*pK k=23*4^Z.of_nat k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. unfold uK in Y. rewrite pK_l. lia.
Qed.
Local Open Scope Z_scope.
(* At most every second visit has the larger multiplier 4l-3, so 3l
   a visit covers both. *)
Definition covers k i V h :=
 0<V /\ 16*(3*lamT i)^Z.of_nat h*V<=row_scale k i.
(* The last date that is surely paid for a row with a rows above it, the
   contact row included. A row makes nine visits before the first visit of
   the next row, and four for each of its visits. *)
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma age_floor a : (a+9<=bound_age a)%nat.
Proof. induction a;cbn [bound_age];lia. Qed.
Lemma bound_exact a : (bound_age a+4=13*4^a)%nat.
Proof. induction a as [|a IH];[reflexivity|]. cbn [bound_age]. rewrite Nat.pow_succ_r'. lia. Qed.
(* The first two budgets are tight. The remaining slack is
   38/3 times (4^d - 1 - 3d) for d=k-4. *)
Lemma budget_size k : (4<=k)%nat ->
 150*Z.of_nat (bound_age (k-4))+2*Z.of_nat k+601+36*Z.of_nat (k-4)<=pK k.
Proof.
 intro K. pose proof (scale_level k ltac:(lia)) as E. pose proof (f_equal Z.of_nat (bound_exact (k-4))) as B.
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow in B. change (Z.of_nat 4) with 4 in B.
 replace (Z.of_nat k) with (Z.of_nat (k-4)+4) in E by lia.
 rewrite Z.pow_add_r in E by lia.
 pose proof (lin3e137_cnt.pow4_lin (k-4)). lia.
Qed.
(* The root pays for all its dates up to the bound: three dates cost
   113 bits, and the bound is a multiple of three. *)
Theorem covers_root k : (3<=k)%nat ->
 covers k 0 (lin3h17_e546_gate.startMass false k) (bound_age (k-3)).
Proof.
 intro K. destruct (lin3e547_unit.initial_ratio k K) as (X & B & S & _ & H). split;[exact S|].
 pose proof (bound_exact (k-3)) as E. pose proof (scale_level k ltac:(lia)) as Sc.
 assert (M:exists m,bound_age (k-3)=(3*m)%nat).
 { clear. induction (k-3)%nat as [|a [m IH]];[exists 3%nat;reflexivity|exists (4*m+4)%nat;cbn [bound_age];lia]. }
 destruct M as [m M]. rewrite M in *.
 assert (Size:174+2*Z.of_nat k+113*Z.of_nat m<=35+pK k).
 { apply (f_equal Z.of_nat) in E. rewrite Nat2Z.inj_add,!Nat2Z.inj_mul,Nat2Z.inj_pow in E. change (Z.of_nat 4) with 4 in E.
   assert (Ek:Z.of_nat k=Z.of_nat (k-3)+3) by lia. rewrite Ek in *. rewrite Z.pow_add_r in Sc by lia. change (4^3) with 64 in Sc.
   pose proof (lin3e137_cnt.pow4_lin (k-3)). lia. }
 apply (Z.mul_le_mono_pos_r _ _ _ B). change (row_scale k 0) with (lin3e27_geo.lam2*lin3e309_factors.root_power k). change (lamT 0) with lin3e27_geo.lam2.
 set (s:=lin3h17_e546_gate.startMass false k) in *. set (b:=lin3e309_factors.base_power k) in *. set (x:=lin3e309_factors.root_power k) in *.
 assert (Rate:(3*lin3e27_geo.lam2)^Z.of_nat (3*m)<=2^(113*Z.of_nat m)).
 { rewrite Nat2Z.inj_mul,!Z.pow_mul_r by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;unfold lin3e27_geo.lam2;lia|apply Z.leb_le;reflexivity]. }
 rewrite <-!Z.mul_assoc. refine (Z.le_trans _ (2^4*(2^(113*Z.of_nat m)*(2^(170+2*Z.of_nat k)*x))) _ _ _).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;unfold lin3e27_geo.lam2;lia|exact Rate|apply Z.mul_nonneg_nonneg;lia|exact H].
 - rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia. refine (Z.le_trans _ (2^(35+pK k)*x) _ _ _).
   + apply Z.mul_le_mono_nonneg_r;[lia|apply Z.pow_le_mono_r;lia].
   + rewrite Z.pow_add_r by (unfold pK;lia). change (2^pK k) with b. rewrite (Z.mul_shuffle0 _ b x).
     apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg_r;[lia|apply Z.leb_le;reflexivity].
Qed.
End lin3e641_seed.

Module lin3e550_scale.
Import lin3e38_k2 lin3e39_inst lin3h17_e546_gate lin3e547_bounds lin3e305_room lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque limitMass.
Lemma root_constant ka : (3<=ka)%nat -> 16*kapT ka 0<=row_scale ka 0.
Proof.
 intro K. pose proof (proj1 (ceiling_bounds ka K)).
 change (16*kap2K ka<=68317413376*root_power ka). lia.
Qed.
End lin3e550_scale.

Module lin3h14_line.
Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e92_inv lin3e224_class lin3e227_relay.
Local Open Scope Z_scope.
Notation massZ ka x := (vL lam2 (kap2K ka) x) (only parsing).
Theorem mass_form ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka i t)=magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)).
Proof.
 intros K E. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K i (2+t)%nat E). reflexivity.
Qed.
Lemma yq_shift ka i j :
 (2<=j)%nat -> expOK i j -> Yq ka (i+3) (S j)=16336*Yq ka i j.
Proof.
 intros J E. unfold expOK in E. unfold Yq. rewrite !p2_pow.
 replace (S j-2)%nat with (S (j-2)) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (4*Z.of_nat (i+3)-6-8*Z.succ (Z.of_nat (j-2)))
   with (4+(4*Z.of_nat i-6-8*Z.of_nat (j-2))) by lia.
 rewrite Z.pow_add_r by lia. change (2^4) with 16. ring.
Qed.
Theorem shift_mass ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka (i+3) (S t))=16336*massZ ka (balanceAt ka i t).
Proof.
 intros K E.
 rewrite (mass_form ka (i+3) (S t) K) by (unfold expOK in *;lia).
 rewrite (mass_form ka i t K E).
 change (2+S t)%nat with (S (2+t)).
 rewrite (yq_shift ka i (2+t) ltac:(lia) E). ring.
Qed.
End lin3h14_line.

Module lin3e599_cross.
Import lin3e203_ret lin3e532_budget lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Lemma cross_budget I p f :
 p+3<=I -> creditAt I p f -> (power p<=Z.of_nat f)%Z.
Proof.
 intros A H. pose proof (compare_p4 _ _ A). unfold creditAt,power in *.
 rewrite <-!p4_eq in *. lia.
Qed.
End lin3e599_cross.

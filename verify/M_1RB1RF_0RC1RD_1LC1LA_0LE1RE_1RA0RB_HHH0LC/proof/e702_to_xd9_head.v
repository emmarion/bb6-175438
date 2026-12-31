(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import one_fall b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_e24_law_p1 d25_to_s5_absorb e108_to_xv8_fall e15_to_e17_bval
 e17_to_e54_endl e22_aend_to_aend e237_to_xx0_contact e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count v07_to_xw2_touch
 w58_to_xw2_room.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_inside.
Import lin3e9_unit lin3e15_psi lin3e35_kap lin3e38_sz lin3e41_tow lin3e525_tick lin3e774_residue lin3e35_hcr lin3e772_index.
Local Open Scope Z_scope.
Local Opaque AP.
(* the prices at which the row merges with its train *)
Definition trainPrice d x := 0<=x /\ 15*chargeAt (dP d) x<=352*scale (dP d).
Lemma train_cap d x :
 RegSz (dP d) -> trainPrice d x ->
 x<=AP (dP d).
Proof.
 intros R (_ & M).
 rewrite AP_R by exact R. pose proof (pow4_L (dP d)) as E.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 pose proof (proj1 R). pose proof (LpN_lin (dP d)). unfold scale,chargeAt in *. lia.
Qed.
End lin3e774_inside.

Module lin3v04_base.
Import lin3e9_unit lin3e9_inv lin3e525_tick lin3e774_residue lin3e772_index lin3e38_sz lin3e35_kap lin3e35_wok.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
(* The residue c of a class puts every price of it 4 T + 20 above a multiple of 4^(h+2). With room on both sides it stays away from zero.
   T is the target of a row, and for the root the value of its last h digits plus 2. *)
Theorem class_apart P h c T q x : RegSz P -> (3*h+4<=P)%nat -> marginSize P<scale h -> marginSize P<4*T+20 -> 4*T+20+marginSize P<scale (S (S h)) -> (2 | T) ->
 AP P-(c-3)=T+q*mZ h -> x mod mZ h=c -> lin3xu2_seed.apart P h x.
Proof.
 intros Rg S3 M L U T2 E X. split;[exact S3|]. destruct (scale_div (S (S h)) P ltac:(lia)) as [v V].
 exists (4*T+20),(q-x/mZ h-8*v). split;[|split;[destruct T2 as [e ->];lia|exact (conj L (conj U M))]].
 pose proof (mZ_pos h) as M0. pose proof (Z.div_mod x (mZ h) ltac:(lia)) as D. rewrite X in D.
 assert (M4:scale (S (S h))=4*mZ h) by (rewrite scaleS;reflexivity).
 rewrite (AP_R P Rg) in E. pose proof (L_A P Rg) as Q. fold (scale P) in Q.
 unfold lin3e775_seed.lowStart,chargeAt. rewrite M4 in V |- *. clear - E D V Q. lia.
Qed.
Theorem base_apart k r : (3<=k)%nat -> atRoot k r -> lin3xu2_seed.apart (PK k) (hK k) r.
Proof.
 intros K [q E]. pose proof (h_bd k K) as Hh. pose proof (P_l k K) as Pl. pose proof (lK_4 k ltac:(lia)) as Lk.
 pose proof (LpN_lin (k-1)) as Hl. fold (lK k) in Hl. pose proof (mZ_pos (hK k)) as M0.
 assert (M4:mZ (hK k)=4*scale (hK k)) by (exact (scaleS (hK k))). rewrite M4 in *.
 assert (G:256*4^Z.of_nat k<=scale (hK k)) by (change 256 with (4^4);rewrite <-Z.pow_add_r by lia;apply Z.pow_le_mono_r;lia).
 assert (Lz:3*Z.of_N (lK k)+1=4^Z.of_nat k) by (pose proof (f_equal Z.of_N Lk) as L;rewrite N2Z.inj_pow,nat_N_Z in L;change (Z.of_N 4) with 4 in L;lia).
 set (T:=AP (PK k)+3-r-q*(4*scale (hK k))).
 apply (class_apart _ _ (r mod mZ (hK k)) T (q+r/mZ (hK k)));[exact (regP k K)|lia|unfold marginSize;lia|unfold marginSize,T;lia|rewrite !scaleS;unfold marginSize,T;lia|exists (8*T-160*4^Z.of_nat k-24*scale (hK k)+1);unfold T;clear - E;lia| |reflexivity].
 rewrite Z.mod_eq by lia. unfold T. rewrite M4. ring.
Qed.

End lin3v04_base.

Module lin3v08_short.
Import lin3e775_bill lin3e775_walk lin3e35_cst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation ChSz := lin3e39_sz.ChSz.
(* The switch of the head charges exactly the digit sum of the next width. *)
Lemma short_charge q n T : let p:=(q+n+2)%nat in
 shortCost q n T=shortE n T+2*Z.of_nat p+6+Z.of_N (lin3e35_kap.kapG 1 (S p)).
Proof.
 intro p. unfold shortCost. cbv zeta. replace (q+n+3)%nat with (S p) by (unfold p;lia).
 rewrite psiE_gen. pose proof (cOv_gen p). lia.
Qed.
Lemma short_cost_form P q n T : ChSz P -> (q+n=2*P)%nat ->
 shortCost q n T=shortE n T+6*Z.of_nat P+12.
Proof.
 intros (_ & K1 & _) E. rewrite short_charge, E.
 replace (S (2*P+2)) with (2*P+3)%nat by lia. rewrite K1. lia.
Qed.
End lin3v08_short.

Module lin3e775_law.
Import lin3e9_unit lin3e775_seed lin3e775_clock.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition priceSeek p x := seek p (lowStart p x) (KR p-3*x+6).
End lin3e775_law.

Module lin3exk_contact.
(* the shorter child at the root's contact, for the whole band 352 X < 15 A <= 472 X (X = 4^P, A = 12P+16+4x; to leading order 88/15 < x/X <= 118/15). For any level k >= 3. *)
Import lin3e9_unit lin3e774_residue lin3e27_merge lin3e35_kap lin3e772_index lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e38_sz
 lin3b1_jump lin3e35_hcr lin3r13_psi.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma low_root P x a b G :
 RegSz P -> 352*scale P<15*chargeAt P x ->
 contactData P x G a b ->
 lowAim P a G=lowStart P x /\ label a b=KR P-3*x+6 /\ (a<=LpN (S P))%N /\ (0<=lowStart P x -> (1<=a)%N).
Proof.
 intros R High C. destruct C as (Ha & Hg & B & U).
 pose proof (lin3e40_lvg.six_long P ltac:(pose proof (proj1 R);lia)) as Am. set (e:=(6*LpN P-G)%N). pose proof (pow4_L P) as L. rewrite Nat2Z.inj_succ,Z.pow_succ_r in L by lia.
 pose proof (proj1 R) as Big. pose proof (LpN_lin P) as LB. unfold scale in High.
 assert (E0:Z.of_N e<=32*Z.of_nat P+24 /\ Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e).
 { unfold e. lia. }
 destruct E0 as [E0 J].
 split.
 - unfold lowAim,lowStart,scale,chargeAt. rewrite (low_correction P ltac:(lia)),(proj1 (proj2 R)).
   rewrite (KR_R _ R) in B. lia.
 - split;[unfold label;lia|]. split.
   + destruct (N.le_gt_cases a (LpN (S P)));[lia|].
     pose proof (bank_comparison P a x e R Ha J ltac:(lia)) as F.
     unfold edgeAt in F. pose proof (N2Z.is_nonneg e). lia.
   + intro Pos. unfold lowStart,scale,chargeAt in Pos. pose proof (lin3s7_blk.LpN_S (P-1)) as L1. pose proof (LpN_lin (P-1)). replace (S (P-1)) with P in L1 by lia.
     pose proof (lin3e16_turn.bOf_psi _ _ Ha) as E. rewrite J in E.
     rewrite (psiO_R P R),(cQ_R P R),(KR_R P R) in E.
     unfold psi at 1 in E. lia.
Qed.
End lin3exk_contact.

Module lin3xd0_room.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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

Module lin3xu2_fall.
(* The cascade for every strip index j.
   later j q n T v : from a dropped marker v (register size q, n train markers ahead, value T < 0), j more drops: the markers left and the final state.
   The machine does it, any j: lin3xu9_cast.later_runG.
   shortEnd     : from the last dropped marker the shorter child is built; lin3xu9_cast.short_endG.
   place_end    : or the register falls as a whole train of its own size (value T <= -(8 LpN q + 6)). *)
Import lin3e82_word lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3d25_comp lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e20_zone lin3e20_asc
 lin3e24_end lin3e24_law lin3e108_end lin3e35_hcr lin3e35_kap lin3e35_cst lin3e774_residue lin3e775_drop lin3e775_base lin3e775_clock lin3e775_bill
 lin3e775_finish lin3e775_walk lin3xu2_seek.
Local Open Scope Z_scope.
Fixpoint later (j q n:nat) (T v:Z) : list Z * (nat*nat*Z*Z) :=
 match j with
 | O => ([],(q,n,T,v))
 | S i => let '(u,Y,w):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
          let '(ws,f):=later i (q-1+(n-u)) u Y w in (v::ws,f)
 end.
Definition leftOf (ws:list Z) : list N := rev (map Z.to_N ws).

(* the last marker: the shorter child *)
Definition shortEnd q n T v := exists i m c,bill q n T i m c /\
 forall g l rr,(c<=g)%N -> freshAt q n T v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->* post q n v i m (g-c) l rr.
Lemma short_cost P q n T i m c :
 (q+n<=2*P)%nat -> bill q n T i m c ->
 shortCost q n T+4<=256*scale P*scale P+66*Z.of_nat P+120.
Proof.
 intros J (I & Cb & _ & V). unfold shortCost. cbv zeta.
 replace (q+n+3)%nat with (S (q+n+2)) in * by lia.
 pose proof (pow4_L (S (q+n+2))) as L. fold (scale (S (S (q+n+2)))) in L.
 assert (B:scale (S (S (q+n+2)))<=scale (4+(P+P))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 rewrite !scale_add in B. change (scale 4) with 256 in B.
 rewrite psiE_gen. pose proof (kapG_le 1 (q+n+2)). pose proof (proj1 (cOv_spec (S (q+n+2)))).
 unfold psi in V. nia.
Qed.

(* the last marker: the register falls as a train of its own size q in front of the n old markers *)
Theorem place_end p q n T v l Bs g R :
 (1<=q<=2*p)%nat -> T< -marginSize p -> T+8*Z.of_N (LpN q)+6<=0 -> 6<=v -> ge2 Bs ->
 freshAt q n T v (ls l (btoks Bs)) (Dd *> [S0]^^(N.to_nat g) *> den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (N.of_nat (6*Lp q+2)) (runsA q (Some (Z.to_N (-T-8*Z.of_N (LpN q)-6))) (runsA n (Some g) R)).
Proof.
 intros Q M Fall V6 HB. pose proof (reserve_big p q T ltac:(lia) M) as Rs.
 set (Rt:=runsA n (Some g) R).
 assert (E:End24 (Z.to_N v::Bs) (q-1) (freshN q) 2 (Z.to_N (reserve q T)) (den Rt 0inf) (Z.to_N v::Bs) (N.of_nat (6*Lp q+2))
    (runsA q (Some (Z.to_N (-T-8*Z.of_N (LpN q)-6))) Rt)).
 { pose proof (UKg_gen q ltac:(lia)) as K. unfold UKg in K. change (lin3e9_inv.kap q) with (kapG 3 q) in K.
   unfold reserve in Rs |- *.
   refine (E_free (Z.to_N v::Bs) q (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8-Uout q) (Z.to_N (-T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8)) _ Rt ltac:(lia) _ _ _);lia. }
 destruct (end24_run l _ _ _ _ _ _ _ _ _ E ltac:(constructor;[lia|exact HB])) as (Run & _ & _).
 unfold Arr in Run. unfold freshAt.
 change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs) in Run. rewrite lin3w_wipe.ls_append in Run.
 replace (S (q-1)) with q in Run by lia. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) in Run by lia.
 replace (N.to_nat (Z.to_N (reserve q T))) with (Z.to_nat (reserve q T)) in Run by lia.
 replace (N.to_nat (freshN q)) with (2*Lp q-2)%nat in Run by (pose proof (fresh_block q);lia). rewrite (proj1 (fresh_word q ltac:(lia))) in Run.
 unfold Rt in Run at 1. rewrite denA_some in Run by lia. exact Run.
Qed.
End lin3xu2_fall.

Module lin3xu2_core.
(* The cascade as one part of a visit, for every strip index j. A climber of size P with price x meets the slot of a row. X = 4^P, A = chargeAt P x, w =
   15A/X.
   Strip j (`onStrip`): (512 - 160/4^j) X < 15A <= (512 - 40/4^j) X, that is 352..472 (j = 0), 472..502, 502..509.5,
   509.5..511.375, ... -> 512.
   The visit leaves j + 1 markers, the token and the word WOv(2P+3-j). If n markers remain, the last step bounds the price by 8·4^n.
   When n = P there was no step and the final price is the starting value plus raise P j.
   There are two entries: lin3xu9_cast.visitBG from the contact inside the slot (lin3e27_merge.contactData; needs 4x <= KR, w <= about 480) and lin3xu9_cast.visitHG from the contact
   behind the surviving six-gap marker (`highSlot`; w > about 480), where the first two labels change places. No route or level enters. *)
(* Numbers. *)
Import lin3r_rules lin3r_round lin3b1_jump lin3d28_dd lin3e9_unit lin3e9_inv lin3e20_zone lin3e772_index lin3e774_residue lin3e775_base lin3e775_seed
 lin3e775_clock lin3e775_law lin3e775_bill lin3e775_finish lin3xu2_seed lin3xu2_fall.
Local Open Scope Z_scope.
Local Opaque KR.
Definition onStrip P j x := 15*(lowStart P x+raise P j)<8*scale P /\ 8*scale P<=15*(lowStart P x+raise P (S j)).
Lemma strip_zero P x : onStrip P 0 x -> 15*chargeAt P x<=472*scale P.
Proof. unfold onStrip,lowStart. cbn [raise]. rewrite scaleS. lia. Qed.
(* A price past the first threshold falls on the first strip whose upper edge reaches it. *)
Lemma strip_at P x N : 352*scale P<15*chargeAt P x -> 8*scale P<=15*(lowStart P x+raise P (S N)) ->
 exists j,(j<=N)%nat /\ onStrip P j x.
Proof.
 intro Lo. induction N as [|N IH];intro Hi.
 - exists 0%nat. split;[lia|]. split;[unfold lowStart;cbn [raise];lia|exact Hi].
 - destruct (Z_lt_ge_dec (15*(lowStart P x+raise P (S N))) (8*scale P)) as [A|A].
   + exists (S N). split;[lia|exact (conj A Hi)].
   + destruct (IH ltac:(lia)) as (j & J & On). exists j. split;[lia|exact On].
Qed.
Definition lowered P j x := x-raise P j/4.
Theorem lowered_seed P j x : lowStart P (lowered P j x)=lowStart P x+raise P j.
Proof.
 assert (E:exists c,raise P j=4*c).
 { generalize P. induction j as [|j IH];intro p;cbn [raise];[exists 0;reflexivity|].
   destruct (IH (p-1)%nat) as [c C]. exists (2*scale p+c). rewrite C,scaleS. ring. }
 destruct E as [c C]. unfold lowered,lowStart,chargeAt. rewrite C,(Z.mul_comm 4 c),Z.div_mul by lia. ring.
Qed.
(* The fall, from the two entries. *)
Definition cascade P j x := let '(n,T,v):=priceSeek P x in later j (P+(P-n)) n T v.
Definition cascadeH P i x := let '(n,T,v):=seek P (lowStart P x+2*scale (S P)) (KR P-3*x+6) in later i (P-1+(P-n)) n T v.
Definition sixLabel P := 6*Z.of_N (LpN P)+2.
Definition fallsTo P j x ws q n T v :=
 length ws=j /\ Forall (fun m=>6<=m) ws /\ 6<=v /\ (1<=n<=P)%nat /\ (q+n=P+P-j)%nat /\ T< -marginSize P /\ (n=P -> T=lowStart P x+raise P j).
(* the register stands in its upper half here (a is near 2 LpN P), so only the value below zero is asked, not the lower head digit *)
Definition highSlot P x a b G := (6<=G)%N /\ (a<=2*LpN P)%N /\ lowStart P x+2*scale (S P)<0 /\
 lowAim (P-1) a G=lowStart P x+2*scale (S P) /\ label a b=KR P-3*x+6.
(* The ends. *)
(* `start g l rr` reaches the shorter child whose bill is that of (q, n, T), behind the markers ws and v *)
Definition childOf (start:side -> side -> Q*tape) ws q n T v := exists i m c,bill q n T i m c /\
 forall g l rr,(c<=g)%N -> start l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->* post q n v i m (g-c) (ls l (btoks (leftOf ws))) rr.

(* the other end: past the limit 512 X the register falls as a whole train of its own size.
   `fellAll`: the value after the last drop is below the cost of the whole train. *)
Definition fellAll q T := T+8*Z.of_N (LpN q)+6<=0.
Definition placeTape q n T g R := runsA q (Some (Z.to_N (-T-8*Z.of_N (LpN q)-6))) (runsA n (Some g) R).
End lin3xu2_core.

Module lin3xu9_mark.
(* The bounds for a search and the value at its first negative marker.
   edge n T   : no marker absorbed yet, or the value is within one step below zero.
   last_small : the final price is within 8·4^n of zero at the actual remaining height n. *)
Import lin3e17_law lin3b1_jump lin3e38_sz lin3e774_residue lin3e775_clock lin3xu2_seed lin3xu2_core lin3xu2_seek lin3e775_seed lin3e772_index.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition edge p n T := (n=p \/ -2*scale (S n)<=T) /\ T mod 4=0.
Lemma scale_mod n : (1<=n)%nat -> scale n mod 4=0.
Proof. intro H. destruct n as [|n];[lia|]. rewrite scaleS,Z.mul_comm. apply Z.mod_mul. lia. Qed.
Lemma mod4_add a b : a mod 4=0 -> b mod 4=0 -> (a+2*b) mod 4=0.
Proof. intros A B. rewrite Z.add_mod,Z.mul_mod,A,B by lia. reflexivity. Qed.
Lemma scale_mono a b : (a<=b)%nat -> scale a<=scale b.
Proof. intro H. unfold scale. apply Z.pow_le_mono_r;lia. Qed.
Lemma seek_bound p n : forall T v, edge p n T -> 15*T<8*scale n ->
 let '(u,Y,w):=seek n T v in edge p u Y /\ v<=w<=v+3*scale n /\ (w-v) mod 4=0.
Proof.
 induction n as [|n IH];intros T v Ed B;cbn [seek].
 - split;[exact Ed|pose proof (scale_pos 0);lia].
 - destruct (Z.ltb_spec T 0) as [Neg|A];[split;[exact Ed|pose proof (scale_pos (S n));lia]|].
   rewrite (scaleS n) in B |- *.
   assert (M:edge p n (4*T-2*(4*scale n))).
   { split;[right;rewrite (scaleS n);lia|].
     replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring. apply Z.mod_mul. lia. }
   specialize (IH _ (v+3*T) M ltac:(lia)).
   destruct (seek n (4*T-2*(4*scale n)) (v+3*T)) as [[u Y] w]. destruct IH as [E C]. split;[exact E|pose proof (proj2 Ed);lia].
Qed.
Lemma next_bounds p h s r n T v :
 (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in (q<=p)%nat /\ edge p n (T+2*scale (S q)) /\ 15*(T+2*scale (S q))<8*scale n.
Proof.
 intros R (L & Tr & _) [E M] Top q.
 assert (U:2*scale (S q)=scale (p-n)*(2*scale (S r))).
 { rewrite Z.mul_assoc,(Z.mul_comm _ 2),<-Z.mul_assoc,<-scale_add. do 2 f_equal. unfold q;lia. }
 assert (B:15*(T+2*scale (S q))<8*scale n).
 { rewrite U. pose proof (clock_slope _ _ _ _ _ (2*scale (S r)) Tr). lia. }
 split;[|split;[split;[pose proof (scale_pos (S q));lia|apply mod4_add;[assumption|apply scale_mod;lia]]|exact B]].
 destruct E as [E|E];[unfold q;lia|]. destruct (Nat.le_gt_cases q p);[assumption|].
 pose proof (scale_mono (S (S n)) (S q) ltac:(lia)) as V.
 rewrite (scaleS (S n)), (scaleS n) in V. rewrite (scaleS n) in E. pose proof (scale_pos n). lia.
Qed.
Lemma six_scale p : sixLabel p=8*scale p.
Proof.
 pose proof (LpN_Z p) as E. fold (scale (S p)) in E. rewrite scaleS in E.
 unfold sixLabel. lia.
Qed.
Lemma label_mono a b : (a<=b)%nat -> 6*Z.of_N (LpN a)+2<=6*Z.of_N (LpN b)+2.
Proof. intro H. change (sixLabel a<=sixLabel b). rewrite !six_scale. pose proof (scale_mono a b H). lia. Qed.
Definition shortStop P n (T:Z) : Prop :=
 (n<=P)%nat /\ (P<=2*n+3)%nat /\ T<0 /\ -8*scale n<=T /\ T mod 4=0.
(* If the search starts below zero, use the slope of this strip.
   Otherwise the final step itself bounds the overshoot. *)
Lemma last_small p h s r n T v : (r<=p)%nat -> halted p h s r n T v -> edge p n T -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortStop p n T /\ -T<=8*scale p.
Proof.
 intros R0 (L & (_ & Width & E) & N0 & _) [Ed T4] Sl.
 pose proof (scale_mono n p (proj2 L)). unfold marginSize in N0.
 assert (Bound:-8*scale n<=T).
 { destruct Ed as [->|B];[|rewrite scaleS in B;lia].
   rewrite Nat.sub_diag in E. change (scale 0) with 1 in E.
   pose proof (scale_mono r p R0). rewrite scaleS in Sl. pose proof (scale_pos p). lia. }
 assert (Height:(p<=2*n+3)%nat).
 { destruct (Nat.le_gt_cases (p-n) (n+3)) as [Ok|Bad];[lia|exfalso].
   pose proof (scale_mono (4+n) (p-n) ltac:(lia)) as V. rewrite scale_add in V.
   change (scale 4) with 256 in V. pose proof (scale_pos n). lia. }
 unfold shortStop. lia.
Qed.
(* The first label is supplied by the entering word. Every later label
   starts at six times the length LpN plus two and can gain at most
   three times the original scale. *)
Definition readings p r first (ws:list Z) w :=
 exists tail, ws++[w]=first::tail /\
 Forall (fun z=>sixLabel r<=z<=sixLabel p+3*scale p) tail.
Import lin3e9_unit.
Local Opaque KR.
Definition first_read P j x ws v :=
 exists z, KR P-3*x+6<=z<=KR P-3*x+6+3*scale P /\ readings P (P-j) z ws v.
(* The first label and the charge sum to a fixed quantity after
   weighting by four and three. The remaining labels are bounded by
   the register heights, including when the whole train falls. *)
Lemma label_bounds P j x f hi ws v : RegSz P -> (j+f<=P)%nat ->
 15*(lowStart P x+raise P j)<8*scale P -> x<=9*scale P -> 32*scale P<=hi ->
 first_read P j x ws v ->
 scale f+2<=sixLabel P<=hi /\
 Forall (fun z=>scale f+2<=z<=hi) (ws++[v]).
Proof.
 intros Rg J Top Limit U (z & V & tail & E & Rest).
 pose proof (KR_R P Rg). pose proof (L_A P Rg) as L. pose proof (n_A P Rg) as N.
 pose proof (A_big P Rg) as Big. fold (scale P) in L,N,Big.
 pose proof (raise_nonneg j P). unfold lowStart in Top.
 pose proof (scale_mono f (P-j) ltac:(lia)). pose proof (scale_mono (P-j) P ltac:(lia)).
 pose proof (scale_pos (P-j)). rewrite !six_scale in Rest. rewrite six_scale,E.
 assert (A:scale f+2<=z<=hi) by (unfold chargeAt in *;lia).
 split;[lia|].
 constructor;[exact A|]. eapply Forall_impl;[|exact Rest]. intros y Hy. lia.
Qed.
End lin3xu9_mark.

Module lin3xu9_cast.
(* The register searches for the first negative price, by the same step that merges use (one_fall.step).
   There it drops a marker, or, on the last one, falls through the whole train (one_fall.fall). *)
Import lin3e82_word lin3t_round lin3k_phi lin3d25_train lin3e15_psi lin3e17_word lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core
 lin3xu9_mark lin3r_rules lin3r_round lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e35_hcr lin3e35_kap lin3e38_sz
 lin3e774_residue lin3e774_clock lin3e775_drop lin3e775_base lin3e775_clock lin3e777_bill lin3xu2_seed lin3xu2_seek.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Lemma digits_h p h x : digits p h x -> (2<=h)%nat.
Proof.
 intros (_ & d0 & z0 & _ & _ & _ & _ & M). destruct h as [|[|h]];[| |lia];exfalso;unfold marginSize in M;[change (scale 0) with 1 in M|change (scale 1) with 4 in M];lia.
Qed.
Lemma digits_raise P h i : forall r s,(h+i<=r)%nat -> digits P h s -> digits P h (s+raise r i).
Proof.
 induction i as [|i IH];intros r s H R;cbn [raise];[rewrite Z.add_0_r;exact R|].
 rewrite Z.add_assoc. apply IH;[lia|]. apply (digits_shift _ _ _ 2);[exact R|lia].
Qed.
(* what the left end reads when the register runs dry *)
Definition lab (M:nat) (hb:bool) w (c:nat) := 9+3*Z.of_N (idx w)+(if hb then 3*Z.of_N (LpN M) else 0)+Z.of_nat c.
Lemma lab_price M hb w G Y c : Reg M hb w G Y ->
 lab M hb w c=Y+Z.of_N G+Z.of_N (cellsW w)+Z.of_nat (hdd hb)+Z.of_nat c+2*Z.of_nat M+6.
Proof.
 intros (K & L & G6 & E). pose proof (idx3 w (okG_fex _ K)) as I. rewrite L in I. pose proof (pow4_L M) as Q.
 unfold lab. destruct hb;cbn [bank hdd] in *;lia.
Qed.
Lemma drop_word q w G n T c : (1<=q)%nat -> Reg (S q) false w G T -> 6<=reserve q T ->
 forall l rr,cfgR l c (reg false w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (dts n) rr) -[tm]->*
 freshAt q n T (lab (S q) false w c) l rr.
Proof.
 intros Q (K & L & G6 & E) R l rr. cbn [bank] in E.
 destruct (low_word q w K L) as ([_ B] & Enc & V). set (a:=(idx w+1)%N) in *.
 assert (U:lowAim q a G=T) by (unfold lowAim;lia).
 pose proof (low_descent q a (N.of_nat c) G n Q ltac:(lia) G6 ltac:(rewrite U;lia) l rr) as D.
 rewrite U in D. unfold pos in D. rewrite (Enc false : enc (phiO (S q) (N.to_nat a))=_),Nat2N.id in D.
 replace (label a (N.of_nat c)) with (lab (S q) false w c) in D by (unfold lab,label,a;lia). exact D.
Qed.
Theorem search p h x r : digits p h x -> (h<r<=p)%nat -> forall n t hb w G c Y,
 clock p x t n Y -> (h<n)%nat -> Reg (S r+t) hb w G Y ->
 let '(u,T,v):=seek n Y (lab (S r+t) hb w c) in
 halted p h x r u T v /\
 forall l rr,cfgR l c (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (dts n) rr) -[tm]->* freshAt (r+(p-u)) u T v l rr.
Proof.
 intros D R0. pose proof (digits_h _ _ _ D) as H2. pose proof (proj1 D) as Size.
 assert (Mg:10*Z.of_nat p+21<4^Z.of_nat h) by (destruct D as (_ & d & z & _ & _ & _ & _ & M);unfold marginSize,scale in M;lia).
 induction n as [|n IH];intros t hb w G c Y C H R;[lia|]. pose proof (proj1 C) as Sum.
 cbn [seek]. destruct (Z.ltb_spec Y 0) as [Neg|Pos].
 - destruct (clear_of_zero _ _ _ _ _ _ D C ltac:(lia)) as [N0|N0];[|unfold marginSize in N0;lia].
   pose proof (reserve_big p (r+t) Y ltac:(lia) N0) as Rs. replace (p-S n)%nat with t by lia. split.
   + unfold halted. replace (p-S n)%nat with t by lia.
     split;[lia|]. split;[exact C|]. split;[exact N0|]. split.
     { rewrite (lab_price _ _ _ _ _ _ R). destruct R as (K & L & G6 & E). pose proof (idx3 w (okG_fex _ K)). pose proof (pow4_L (S r+t)). rewrite L in *.
       destruct hb;cbn [bank hdd] in *;lia. }
     split;[exact Rs|]. apply child_shift;(clear - H2 R0 Rs;lia).
   + intros l rr. change (S r+t)%nat with (S (r+t)) in *. destruct hb.
     * destruct (turn t1 (S (r+t)) w G Y (or_intror eq_refl) ltac:(lia) R ltac:(unfold marginSize in N0;pose proof (scale_pos (S (S (r+t))));unfold scale in *;lia))
         as (w1 & G1 & e & R1 & Q1 & Run).
       replace (lab (S (r+t)) true w c) with (lab (S (r+t)) false w1 (e+c)) by
         (rewrite (lab_price _ _ _ _ _ _ R),(lab_price _ _ _ _ _ _ R1);cbn [hdd];clear - Q1;lia).
       exact (evstep_trans _ _ _ _ (Run l c _) (drop_word (r+t) w1 G1 (S n) Y (e+c) ltac:(lia) R1 Rs l rr)).
     * exact (drop_word (r+t) w G (S n) Y c ltac:(lia) R Rs l rr).
 - pose proof (clock_left _ _ _ _ _ _ D C Pos) as [J Left].
   destruct (clear_of_zero _ _ _ _ _ _ D C ltac:(lia)) as [N0|N0];[unfold marginSize in N0;lia|].
   assert (W:4*4^Z.of_nat h<=4^Z.of_nat (S n)) by (rewrite <-q4S;apply Z.pow_le_mono_r;lia).
   destruct (one_fall.step t1 (S r+t) n hb w G Y (or_intror eq_refl) ltac:(lia) (clock_even _ _ _ _ _ _ D C)) as (hb' & w' & G' & R' & Go);
     [unfold marginSize in N0;lia|lia|exact R|]. replace (S (S r+t)) with (S r+S t)%nat in R' by lia.
   destruct Go as (e & Go). set (d:=(e+c)%nat). pose proof (Go c) as Run. fold d in Run. fold (scale (S n)) in R'.
   pose proof (tally t1 _ hb w G hb' w' G' c d ltac:(rewrite (proj1 (proj2 R)),(proj1 (proj2 R'));lia) Run) as Q.
   assert (V:lab (S r+S t) hb' w' d=lab (S r+t) hb w c+3*Y).
   { rewrite (lab_price _ _ _ _ _ _ R),(lab_price _ _ _ _ _ _ R'). pose proof (lin3e22_climb.six_LpN n) as SL. pose proof (lin3e19_can.p4_NZ (S n)) as PZ. fold (scale (S n)) in PZ.
     clear - Q SL PZ. lia. }
   pose proof (IH (S t) hb' w' G' d _ (next_clock _ _ _ _ _ C) ltac:(lia) R') as Z. rewrite V in Z.
   destruct (seek n _ _) as [[u T] v]. destruct Z as [Cert Path]. split;[exact Cert|].
   intros l rr. rewrite lin3e17_val.trainR_S. exact (evstep_trans _ _ _ _ (Run l _) (Path l rr)).
Qed.

(* the register that starts afresh behind a dropped marker, with its head digit 0 *)
Lemma fresh_reg q T : (1<=q)%nat -> 6<=reserve q T -> aim (wFresh q) (Z.to_N (reserve q T))=T+scale (S q) ->
 Reg q true (wFresh q) (Z.to_N (reserve q T)) (T+2*scale (S q)) /\ lab q true (wFresh q) 2=6*Z.of_N (LpN q)+2.
Proof.
 intros Q R A. destruct (fresh_word q Q) as (_ & Ok & _ & Len & Id & _). split.
 - split;[exact Ok|]. split;[exact Len|]. split;[lia|]. unfold aim in A. cbn [bank]. fold (scale (S q)). lia.
 - unfold lab. rewrite Id. pose proof (LpN_ge5 q Q). lia.
Qed.
Theorem next_dropG p h s r n T v0 : digits p h s ->
 (2<=h /\ S h<r<=p)%nat -> halted p h s r n T v0 -> 15*(s+2*scale (S r))<8*scale p ->
 let q:=(r+(p-n))%nat in
 let '(u,Y,v):=seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2) in
 halted p h (s+2*scale (S r)) (r-1) u Y v /\
 forall l rr,freshAt q n T v0 l rr -[tm]->* freshAt (r-1+(p-u)) u Y v (ls l [2%nat;Z.to_nat v0]) rr.
Proof.
 intros Sd R0 (L & Tr & N0 & V6 & Rs & Aim) Top q. fold q in Rs,Aim.
 destruct (fresh_reg q T ltac:(unfold q;lia) Rs Aim) as (Rg & La).
 pose proof (clock_shift _ _ _ _ _ (2*scale (S r)) Tr Top) as C.
 replace (scale (p-n)*(2*scale (S r))) with (2*scale (S q)) in C by
   (replace (S q) with (p-n+S r)%nat by (unfold q;lia);rewrite scale_add;ring).
 assert (W:q=(S (r-1)+(p-n))%nat) by (unfold q;lia).
 pose proof (search p h _ (r-1) (digits_shift _ _ _ 2 r Sd ltac:(lia)) ltac:(lia) n (p-n)%nat true (wFresh q) (Z.to_N (reserve q T)) 2%nat _ C
   ltac:(lia) ltac:(rewrite <-W;exact Rg)) as Z.
 rewrite <-W,La in Z. destruct (seek n _ _) as [[u Y] v]. destruct Z as [Cert Run]. split;[exact Cert|].
 intros l rr. unfold freshAt at 1. replace (Z.to_nat (reserve q T)) with (N.to_nat (Z.to_N (reserve q T))) by lia. exact (Run _ rr).
Qed.

Theorem later_runG p h : (2<=h)%nat -> forall j r s n T v,
 digits p h s -> (h+j<r<=p)%nat -> halted p h s r n T v -> edge p n T -> 15*(s+raise r j)<8*scale p ->
 let '(ws,(q1,u,Y,w)):=later j (r+(p-n)) n T v in
 halted p h (s+raise r j) (r-j) u Y w /\ q1=(r-j+(p-u))%nat /\ edge p u Y /\ readings p (r-j) v ws w /\
 length ws=j /\ Forall (fun m=>6<=m) ws /\
 forall l rr,freshAt (r+(p-n)) n T v l rr -[tm]->* freshAt q1 u Y w (ls l (btoks (leftOf ws))) rr.
Proof.
 intro H2. induction j as [|j IH];intros r s n T v Sd R0 St Ed Top.
 - cbn [later raise]. rewrite Z.add_0_r,Nat.sub_0_r. split;[exact St|]. split;[reflexivity|]. split;[exact Ed|].
   split;[exists (@nil Z);split;[reflexivity|constructor]|]. split;[reflexivity|].
   split;[constructor|]. intros l rr. apply evstep_refl.
 - cbn [later]. cbn [raise] in Top |- *. pose proof (raise_nonneg j (r-1)) as Rn.
   pose proof (next_dropG p h s r n T v Sd ltac:(lia) St ltac:(lia)) as Z.
   cbv zeta in Z. set (q:=(r+(p-n))%nat) in *.
   destruct (next_bounds p h s r n T v ltac:(lia) St Ed ltac:(lia)) as (Q & E & Above).
   fold q in E,Above,Q. pose proof (seek_bound p n _ (sixLabel q) E Above) as Meas.
   unfold sixLabel in Meas.
   pose proof (seek_le n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as Le.
   destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u0 Y0] w0]. cbn [fst] in Le.
   destruct Z as [St1 Run1]. destruct Meas as (E1 & Val & _).
   assert (V6:6<=v) by (unfold halted in St;tauto).
   assert (Bn:(n<=p)%nat) by (unfold halted in St;lia).
   specialize (IH (r-1)%nat (s+2*scale (S r)) u0 Y0 w0 (digits_shift p h s 2 r Sd ltac:(lia)) ltac:(lia) St1 E1 ltac:(lia)).
   replace (q-1+(n-u0))%nat with (r-1+(p-u0))%nat by (unfold q;lia).
   destruct (later j (r-1+(p-u0)) u0 Y0 w0) as [ws [[[q1 u] Y] w]].
   destruct IH as (St2 & Q1 & EndEdge & Read & Len & All & Run2).
   replace (s+(2*scale (S r)+raise (r-1) j)) with (s+2*scale (S r)+raise (r-1) j) by ring.
   replace (r-S j)%nat with (r-1-j)%nat by lia.
   split;[exact St2|]. split;[exact Q1|]. split;[exact EndEdge|]. split.
   { destruct Read as (tail & Eq & All1). exists (ws++[w]). split;[reflexivity|]. rewrite Eq. constructor;[|exact All1].
     pose proof (label_mono (r-1-j) q ltac:(unfold q;lia)).
     pose proof (label_mono q p Q). pose proof (scale_mono n p Bn). unfold sixLabel. lia. }
   split;[cbn [length];lia|]. split;[constructor;assumption|].
   intros l rr. eapply evstep_trans;[apply Run1|].
   unfold leftOf in *. cbn [map rev]. rewrite btoks_app,lin3w_wipe.ls_append.
   replace (ls l (btoks [Z.to_N v])) with (ls l [2%nat;Z.to_nat v]) by (cbn [btoks flat_map app];do 3 f_equal;lia).
   apply Run2.
Qed.

Theorem short_endG p h s r n T v :
 digits p h s -> (h<r<=p)%nat -> halted p h s r n T v -> 8*scale p<=15*(s+2*scale (S r)) ->
 shortEnd (r+(p-n)) n T v.
Proof.
 intros Sd R0 (L & Tr & N0 & V6 & Rs & A) Slope. set (q:=(r+(p-n))%nat) in *.
 pose proof (digits_shift _ _ _ 2 r Sd ltac:(lia)) as D. pose proof (digits_h _ _ _ D) as H2. pose proof (proj1 D) as Size.
 assert (Mg:10*Z.of_nat p+21<4^Z.of_nat h) by (destruct D as (_ & d & z & _ & _ & _ & _ & M);unfold marginSize,scale in M;lia).
 destruct (fresh_reg q T ltac:(unfold q;lia) Rs A) as (Rg & _).
 assert (U:scale (p-n)*(2*scale (S r))=2*scale (S q)) by (replace (S q) with (p-n+S r)%nat by (unfold q;lia);rewrite scale_add;ring).
 assert (E:(2 | T+2*scale (S q))) by (destruct (clock_even _ _ _ _ _ _ Sd Tr) as [z ->];exists (z+scale (S q));ring).
 pose proof (fall_long h p r (15*(s+2*scale (S r))-8*scale p) ltac:(lia) ltac:(lia) ltac:(lia) Mg ltac:(lia) n (p-n)%nat true (wFresh q) (Z.to_N (reserve q T)) (T+2*scale (S q))
   ltac:(lia) ltac:(lia) E ltac:(rewrite <-U;fold (scale n) (scale (p-n));destruct Tr as (_ & _ & Eq);clear - Eq;lia) Rg) as F. fold q in F.
 destruct (finish_fall q n T (wFresh q) (Z.to_N (reserve q T)) 2 v F) as (i & m & c & Cost & Path).
 { change (cellsW (wFresh q)) with (kapG 3 q). rewrite Z2N.id by lia. unfold reserve. lia. }
 exists i,m,c. split;[exact Cost|]. intros g l rr G. unfold freshAt.
 replace (Z.to_nat (reserve q T)) with (N.to_nat (Z.to_N (reserve q T))) by lia. exact (Path g l rr G).
Qed.

(* A slot may be entered before the first drop or just after it.
   Seen labels are already on the stack. Only the new labels appear
   in the tape segment traversed by this run. *)
Definition arrival P h x j seen (start:side->side->Q*tape) ws q n T v :=
 fallsTo P j x (seen++ws) q n T v /\
 halted P h (lowStart P x+raise P j) (P-j) n T v /\ edge P n T /\
 forall l rr,start l rr -[tm]->* freshAt q n T v (ls l (btoks (leftOf ws))) rr.

Lemma enter P h x j seen r i s a b G :
 (2<=h)%nat -> (h+j<P)%nat -> 15*(lowStart P x+raise P j)<8*scale P ->
 (r+length seen=P)%nat -> (length seen+i=j)%nat -> Forall (fun z=>6<=z) seen ->
 digits P h s -> s+raise r i=lowStart P x+raise P j ->
 lowAim r a G=s -> label a b=KR P-3*x+6 -> (6<=G)%N ->
 (a<=2*LpN (S r))%N -> (0<=s -> (1<=a<=LpN (S r))%N) ->
 let '(m,Y,w):=seek P s (KR P-3*x+6) in
 let '(ws,(q,n,T,v)):=later i (r+(P-m)) m Y w in
 arrival P h x j seen (pos r a b G P) ws q n T v /\
 first_read P j x ws v.
Proof.
 intros H2 J Top R L All Sd Raise E U G6 B I.
 pose proof (raise_nonneg i r) as Rn. pose proof (digits_4 _ _ _ Sd) as Mod.
 assert (Tr:clock P s 0 P s) by (apply first_clock;lia).
 assert (F:let '(m,Y,w):=seek P s (KR P-3*x+6) in halted P h s r m Y w /\
   forall l rr,pos r a b G P l rr -[tm]->* freshAt (r+(P-m)) m Y w l rr).
 { destruct (Z_lt_ge_dec s 0) as [Ng|Pos].
   - destruct (clear_of_zero _ _ _ _ _ _ Sd Tr ltac:(lia)) as [N0|N0];[|unfold marginSize in N0;lia].
     pose proof (reserve_big P r s ltac:(lia) N0) as Rs.
     assert (Sk:seek P s (KR P-3*x+6)=(P,s,KR P-3*x+6)) by (destruct P;[lia|];cbn [seek];rewrite (proj2 (Z.ltb_lt _ _) Ng);reflexivity).
     rewrite Sk. unfold halted. rewrite Nat.sub_diag,Nat.add_0_r. split.
     + split;[lia|]. split;[exact Tr|]. split;[exact N0|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rs|]. apply child_shift;lia.
     + rewrite <-U,<-E. apply low_descent;try lia. rewrite E. lia.
   - specialize (I ltac:(lia)). destruct (low_represent r a G I) as (w & K & Lw & Ia & Enc & A).
     assert (Rg:Reg (S r+0) false w G s) by (rewrite Nat.add_0_r;split;[exact K|split;[exact Lw|split;[exact G6|cbn [bank];unfold aim in A;lia]]]).
     pose proof (search P h s r Sd ltac:(lia) P 0%nat false w G (N.to_nat b) s Tr ltac:(lia) Rg) as Z.
     replace (lab (S r+0) false w (N.to_nat b)) with (KR P-3*x+6) in Z by (rewrite <-U;unfold lab,label;lia).
     destruct (seek P s _) as [[m Y] w0]. destruct Z as [Cert Run]. split;[exact Cert|].
     intros l rr. unfold pos. change a with (at_head r false a). rewrite (Enc false). exact (Run l rr). }
 pose proof (seek_bound P P s (KR P-3*x+6) (conj (or_introl eq_refl) Mod) ltac:(lia)) as Meas.
 destruct (seek P s (KR P-3*x+6)) as [[m Y] w].
 destruct F as [St Run]. destruct Meas as (Ed & Val & _).
 pose proof (later_runG P h H2 i r s m Y w Sd ltac:(lia) St Ed ltac:(lia)) as Next.
 destruct (later i (r+(P-m)) m Y w) as [ws [[[q n] T] v]].
 rewrite Raise in Next. replace (r-i)%nat with (P-j)%nat in Next by lia.
 destruct Next as (Last & Width & Edge & Read & Len & Rest & Path).
 split.
 - split.
   + pose proof Last as ((N & M) & _ & Neg & V6 & _). unfold fallsTo.
     rewrite length_app,Forall_app. split;[lia|]. split;[exact (conj All Rest)|].
     split;[exact V6|]. split;[lia|]. split;[lia|]. split;[exact Neg|].
     intro TopSize. subst n. destruct Last as (_ & (_ & _ & E0) & _).
     rewrite Nat.sub_diag in E0. change (scale 0) with 1 in E0. lia.
   + split;[exact Last|]. split;[exact Edge|].
     intros l rr. exact (evstep_trans _ _ _ _ (Run l rr) (Path l rr)).
 - exists w. exact (conj Val Read).
Qed.

(* A register that stopped on a strip ends as the shorter child. *)
Lemma short_after {P h x j ws q n T v} :
 (h+j<P)%nat -> apart P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 fallsTo P j x ws q n T v -> halted P h (lowStart P x+raise P j) (P-j) n T v -> shortEnd q n T v.
Proof.
 intros J W Slope (_ & _ & _ & N & Sum & _) St. rewrite (raise_last j P),Z.add_assoc in Slope by lia.
 replace q with (P-j+(P-n))%nat by lia. exact (short_endG P h _ (P-j) n T v (digits_raise P h j P _ ltac:(lia) W) ltac:(lia) St Slope).
Qed.
Lemma child_after {P h x j seen start ws q n T v} :
 (h+j<P)%nat -> apart P h x -> 8*scale P<=15*(lowStart P x+raise P (S j)) ->
 arrival P h x j seen start ws q n T v -> childOf start ws q n T v.
Proof.
 intros J W Slope [Fall [St [_ Run]]]. destruct (short_after J W Slope Fall St) as (i & m & c & Cost & Finish).
 exists i,m,c. split;[exact Cost|]. intros g l rr Hg.
 exact (evstep_trans _ _ _ _ (Run l _) (Finish g _ rr Hg)).
Qed.

(* The slot of a row: a climber of size P with price x meets the gap G, with 352 X < 15 A <= 472 X
   (X = 4^P, A = chargeAt P x = 12P+16+4x). No route, level or residue enters. *)
Theorem visitBG P h x a b G j :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> apart P h x -> lin3e27_merge.contactData P x G a b -> 15*(lowStart P x+raise P j)<8*scale P ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 arrival P h x j [] (pos P a b G P) ws q n T v /\ first_read P j x ws v.
Proof.
 intros Rg H2 J W C Top. pose proof (raise_nonneg j P) as Rn.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b G Rg High C) as (E & U & B & I).
 pose proof (enter P h x j [] P j (lowStart P x) a b G H2 J Top
   ltac:(cbn;lia) eq_refl (Forall_nil _) W eq_refl
   E U (proj1 (proj1 (proj1 (proj2 C)))) ltac:(lia) (fun A=>conj (I A) B)) as D.
 unfold cascade,priceSeek. destruct (seek P _ _) as [[m Y] w]. exact D.
Qed.
Theorem visitHG P h x a b G i :
 (2<=h)%nat -> (h+S i<P)%nat -> apart P h x -> highSlot P x a b G -> 15*(lowStart P x+raise P (S i))<8*scale P ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 arrival P h x (S i) [sixLabel P] (pos (P-1) a b G P) ws q n T v /\ first_read P (S i) x ws v.
Proof.
 intros H2 J W (G6 & B & Ng & E & U) Top.
 set (s:=lowStart P x+2*scale (S P)) in *.
 pose proof (digits_shift _ _ _ 2 P W ltac:(lia)) as Sd. fold s in Sd.
 assert (All:Forall (fun z=>6<=z) [sixLabel P]) by
    (constructor;[unfold sixLabel;pose proof (LpN_pos P);lia|constructor]).
 pose proof (enter P h x (S i) [sixLabel P] (P-1) i s a b G H2 J Top ltac:(cbn;lia) eq_refl All Sd
   ltac:(unfold s;cbn [raise];ring) E U G6 ltac:(replace (S (P-1)) with P by lia;exact B) ltac:(lia)) as D.
 unfold cascadeH. fold s. destruct (seek P s _) as [[m Y] w]. exact D.
Qed.

(* The other end, past the limit 512 X: the register falls as a whole train of its own size (lin3xu2_core.fellAll). *)
Lemma beyond_strip P j x : (j<=P)%nat -> 512*scale P<15*chargeAt P x ->
 15*(lowStart P x+raise P j)<8*scale P.
Proof.
 intros J Hi. pose proof (raise_closed j P ltac:(lia)) as A.
 pose proof (scale_pos (S P-j)). rewrite scaleS in A. unfold lowStart. lia.
Qed.
End lin3xu9_cast.

Module lin3xh4_merge.
(* Numbers of the short merge at the contact of pair two, 352 < c <= 412: the sizes and residues of the shorter child and of its token. *)
(* Numbers of the shorter child after n of the p levels are left, q + n = 2p. *)
Import lin3e774_residue lin3e775_bill lin3e17_law.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma even_form n T : 15*shortE n T= -(480*(scale n*T))+256*(scale n*scale n)-76.
Proof. unfold shortE. pose proof (lin3e22_aend.fall_price n T) as F. fold (scale n) in F. lia. Qed.
Lemma even_mod n T : shortE n T mod 4=0.
Proof. unfold shortE. lia. Qed.
Lemma token_form n T : (1<=n)%nat ->
 3*shortToken n T=3*shortE n T+8*scale n+22-3*T.
Proof.
 intro N. unfold shortToken. pose proof (qK_closed (n-1)) as Q.
 replace (S (S (n-1))) with (S n) in Q by lia. fold (scale (S n)) in Q.
 rewrite scaleS in Q. lia.
Qed.
End lin3xh4_merge.

Module lin3xu9_price.
(* What stands behind the cascade, for any register size and any number j of drops.
   cost_sum   : the bill of the shorter child plus the room its frozen word needs is E + 8 L + 8: a multiple of 4 whatever the word's size is (the digit sums cancel).
   gap_range  : the gap in front of the word lies in the walk's range.
   marker_trail: the markers of the walk read as a trail (first one = the head). *)
Import lin3xu2_fall lin3b1_jump lin3b2_rle lin3e20_zone lin3e774_residue lin3e775_bill lin3e775_walk lin3e35_kap.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Import lin3xw2_room.
Lemma cost_sum side q n T : let p:=(q+n+2)%nat in
 shortCost q n T+Z.of_N (needB side p)=shortE n T+8*Z.of_N (LpN (topB side p))+8.
Proof.
 intro p. assert (P:(2<=p)%nat) by (unfold p;lia).
 pose proof (need_cells side p P) as C. rewrite lin3e51_wakef.fzcl_eq in C.
 pose proof (lin3e98_real.fz_cells p ltac:(pose proof (lin3c1_entry.Lp_ge5 p ltac:(lia));lia)).
 pose proof (lin3e775_drop.successor_kap p ltac:(lia)).
 rewrite lin3v08_short.short_charge,LpN_eq. fold p. lia.
Qed.
(* Subtract the train and frozen word together. For either reader, the
   gap loses a multiple of four and therefore keeps the residue of w. *)
Lemma paid_gap side q n T w a b : let p:=(q+n+2)%nat in
 let d:=needB side p in let L:=LpN (topB side p) in
 let c:=shortCost q n T in let h:=Z.to_N (w-4-c) in
 T<=0 -> 0<=a -> shortE n T+8*Z.of_N L+12+a<=w -> w<=b ->
 0<=c<=w-4 /\ (d<=h)%N /\ a<=Z.of_N (h-d)<=b /\
 Z.of_nat (lin3e105_skel.rN (h-d))=w mod 4.
Proof.
 intros p d L c h N A Lo Hi.
 pose proof (cost_sum side q n T) as Sum. cbv zeta in Sum. fold p d L c in Sum.
 assert (C:shortE n T<=c) by (unfold c;rewrite lin3v08_short.short_charge;lia).
 pose proof (scale_pos n) as S. pose proof (lin3xh4_merge.even_form n T) as E.
 assert (Rest:Z.of_N (h-d)=w-12-shortE n T-8*Z.of_N L) by (unfold h;lia).
 unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Rest. change (Z.of_N 4) with 4.
 pose proof (lin3xh4_merge.even_mod n T). lia.
Qed.
(* A common bound for the token and the charge. The original register
   gives only the upper scale X. The lower bound uses the stopping height. *)
Theorem gap_range X n T : (1<=n)%nat -> scale n<=X -> 1000000<=X -> -8*X<=T<0 -> T mod 4=0 ->
 0<=shortE n T /\ 15*shortE n T<=4096*(X*X) /\
 lin3e105_skel.rN (Z.to_N (shortToken n T-2))=O /\
 16*(scale n*scale n)<=Z.of_N (Z.to_N (shortToken n T-2))<=275*(X*X).
Proof.
 intros N S B L M. pose proof (lin3xh4_merge.token_form n T N) as Tk.
 pose proof (lin3xh4_merge.even_form n T) as E. pose proof (scale_pos n) as H.
 set (s:=scale n) in *.
 assert (Sq:0<=s*s<=X*X) by (split;[apply Z.square_nonneg|apply Z.mul_le_mono_nonneg];lia).
 assert (St:s<=s*(-T)<=8*(X*X)).
 { split.
   - rewrite <-(Z.mul_1_r s) at 1. apply Z.mul_le_mono_nonneg_l;lia.
   - replace (8*(X*X)) with (X*(8*X)) by ring. apply Z.mul_le_mono_nonneg;lia. }
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 split;[lia|]. split;[lia|]. split;[|rewrite Z2N.id by lia;lia].
 unfold lin3e105_skel.rN. apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
 change (Z.of_N 4) with 4. lia.
Qed.
Lemma gaps_many ms : forall m t,
 lin3e9_ret.gapsR (rev (map Z.to_N (m::ms))) t=[S0]^^(N.to_nat (Z.to_N (m-2))) *> lin3e9_inv.trailR (map (fun m=>Z.to_N (m-2)) ms) ([S1]^^6 *> t).
Proof.
 intros m t. cbn [map]. rewrite lin3e9_ret.gapsR_trail,map_map. replace (Z.to_N (m-2)) with (Z.to_N m-2)%N by lia. do 2 f_equal. apply map_ext. intro z. lia.
Qed.
Theorem marker_trail ka ws v g Rt : Forall (fun m=>p4 (P0K ka)+2<=m<=64*p4 (PK ka)) (ws++[v]) ->
 exists vs,length vs=length ws /\ Forall (lin3e707_token.broad ka) (Z.to_N (List.hd v ws-2)::vs) /\
 lin3e9_ret.gapsR (Z.to_N v::leftOf ws) ([S0]^^(N.to_nat g) *> den Rt 0inf)=
  [S0]^^(N.to_nat (Z.to_N (List.hd v ws-2))) *> den (trailRuns (vs++[g]) Rt) 0inf.
Proof.
 intro B. exists (map (fun m=>Z.to_N (m-2)) (tl (ws++[v]))).
 assert (E:ws++[v]=List.hd v ws::tl (ws++[v])) by (destruct ws;reflexivity).
 assert (Side:Z.to_N v::leftOf ws=rev (map Z.to_N (ws++[v]))) by (rewrite map_app,rev_app_distr;reflexivity).
 split;[apply (f_equal (@length Z)) in E;rewrite length_app in E;rewrite length_map;cbn [length] in E;lia|]. rewrite Side.
 rewrite E in B |- *. cbn [tl]. split.
 - apply (Forall_map (fun m=>Z.to_N (m-2)) _ (_::_)). revert B. apply Forall_impl. intros x X. pose proof (lin3e93_sweep.four_pos (P0K ka)).
   unfold lin3e707_token.broad. rewrite Z2N.id by lia. lia.
 - rewrite gaps_many,trailRuns_den,trailR_app,trailR_one. reflexivity.
Qed.
End lin3xu9_price.

Module lin3xw8_pick.
Import lin3b1_jump.
Local Open Scope Z_scope.
Lemma lp_mono a b : (a<=b)%nat -> Z.of_N (LpN a)<=Z.of_N (LpN b).
Proof. intro H. pose proof (lin3xu9_mark.label_mono a b H). lia. Qed.
End lin3xw8_pick.

Module lin3xd9_head.
(* the closing token that drops to the word q = P-1 in front of a whole train P, reaches the first marker (0 <= Y) and
   switches there (2Y < 4^P): it runs through the whole train.  x is the token at scale P, Y = 33*4^P - chargeAt P x. *)
Import lin3e35_kap lin3e35_wok.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma scaleP ka : (3<=ka)%nat -> exists q,PK ka=S q /\ (2<=hK ka<q)%nat /\ (100<=q)%nat.
Proof.
 intro K. pose proof (h_bd ka K) as Hh. pose proof (P_l ka K) as PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl. exists (PK ka-1)%nat. lia.
Qed.
End lin3xd9_head.

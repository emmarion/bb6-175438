(* lin3xu9_lift: THE CASCADE AT A STOP'S MERGE (pair two).  X = 4^PK, A = the merge's deficit.
   fam_base  : the stop's residue (goodE) holds for every seed of the cascade (all of lin3v04_base.base_seed's multiples).
   base_drops: 352 X < 15 A <= 480 X, one theorem: strip 0 (to 472) leaves one marker, strip 1 (472..480) two, then the gap and the word WOv(2PK+3) or WOv(2PK+2).
   It contains lin3xu4_merge.base_mergeW (352..472).  Mentions no margin / rOK / commonT. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d28_dd lin3d40_bridge lin3e0_fastphi lin3e17_law lin3e17_ret lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e213_train lin3e216_room lin3e221_blocks lin3e223_place lin3e223_token lin3e35_cst lin3e35_hcr lin3e35_kap lin3e35_wok lin3e37_lean lin3e38_sz lin3e39_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e772_index lin3e774_clock lin3e774_residue lin3e774_switch lin3e775_base lin3e775_bill lin3e775_budget lin3e775_drop lin3e775_seed lin3e775_walk lin3e83_law lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3f14_gap lin3m2_ahalf lin3r_round lin3r_rules lin3s7_blk lin3v04_base lin3v04_land lin3v04_res lin3v04_short.
From L3 Require lin3e16_turn lin3r13_psi lin3e775_clock lin3e775_child lin3e775_finish lin3e775_fit lin3e775_room lin3e775_short lin3e775_contact lin3e707_token lin3e103_asc lin3v08_short lin3v04_res lin3v04_short.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3d28_dd lin3m2_ahalf lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e775_seed lin3e35_hcr lin3e772_index lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e212_merge lin3e213_pair lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3e775_base lin3e775_drop lin3e775_bill lin3e775_walk lin3e775_budget lin3e17_ret lin3d40_bridge lin3e37_lean lin3e223_place lin3e223_token lin3e216_room lin3e213_train lin3e17_law lin3e35_cst lin3e83_law lin3v04_base lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation reserve := lin3e775_drop.reserve.
Local Notation ChSz := lin3e39_sz.ChSz.
From L3 Require Import lin3e775_clock lin3e775_finish.
Local Notation marginSize := lin3e774_residue.marginSize.
From L3 Require Import lin3xh4_merge lin3xt9_core.
From L3 Require Import lin3e774_land lin3e775_base lin3e775_law lin3xu2_seed lin3xu2_fall lin3xu2_core.
From L3 Require Import lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit lin3xu9_price.
From L3 Require lin3xu9_route lin3e707_token lin3e9_ret lin3e37_lean.
Lemma drops_h ka : (3<=ka)%nat -> (2<=hK ka /\ 4*hK ka+10<=PK ka)%nat.
Proof. intro K. pose proof (h_bd ka K). pose proof (P_l ka K) as L. unfold lK in L. pose proof (LpN_lin (ka-1)). lia. Qed.
Theorem fam_base ka x : (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> fam goodE (PK ka) (hK ka) x.
Proof.
 intros K R s [z E]. pose proof (mZ_pos (hK ka)) as M0.
 pose proof (base_seed ka (x-z*mZ (hK ka)) 24 K) as B. cbv zeta in B.
 assert (R1:(x-z*mZ (hK ka)) mod mZ (hK ka)=clK ka) by (replace (x-z*mZ (hK ka)) with (x+(-z)*mZ (hK ka)) by ring;rewrite Z.mod_add by lia;exact R).
 assert (Es:24*scale (PK ka)-chargeAt (PK ka) (x-z*mZ (hK ka))=s).
 { rewrite E. unfold lowStart,chargeAt. rewrite (scaleS (S (hK ka))). change (mZ (hK ka)) with (scale (S (hK ka))). ring. }
 rewrite Es in B. exact (B R1).
Qed.
(* a Walk whose markers read as the head hd and the trail vs, g in front of the frozen word *)
Definition dropEnd ka j l (Bs0:list nat) src (R:list run) := exists hd vs g p rest Rt Bs,
 length vs=j /\ (L6K ka<=hd)%N /\ lin3e707_token.broad ka hd /\ lin3xu9_route.dropsRear ka vs g p rest Rt R /\ ge2 Bs /\
 lin3e9_ret.gapsR Bs ([S0]^^(N.to_nat g) *> den Rt 0inf)=[S0]^^(N.to_nat hd) *> den (trailRuns (vs++[g]) Rt) 0inf /\
 src -[tm]->+ Walk (ls l Bs0) Bs (g+2)%N Rt.
Definition gapSize ka w := 2*p4 (upperP ka)<=Z.of_nat w<=40*p4 (upperP ka) /\ Z.of_nat w mod 4=3.
Lemma upper_square ka : (3<=ka)%nat -> 4096*(scale (PK ka)*scale (PK ka))<=p4 (upperP ka).
Proof.
 intro K. set (P:=PK ka).
 pose proof (compare_p4 (S (S (sizeM ka))) (upperP ka) ltac:(rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia)) as L2.
 rewrite !fourS in L2. rewrite (p4_eq (sizeM ka)) in L2. unfold sizeM,PEof in L2. fold P in L2.
 replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4) in L2 by lia.
 rewrite !Z.pow_add_r in L2 by lia. change (4^4) with 256 in L2. fold (scale P) in L2. lia.
Qed.
(* from a slot visit to the walk, any strip *)
Theorem slot_drops ka x a b e j (Bs0:list nat) l w R src : let P:=PK ka in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> lin3xt9_core.ddSlot P x e a b -> (hK ka+j<P)%nat -> onStrip P j x -> 15*chargeAt P x<=480*scale P -> gapSize ka w ->
 src=pos P a b (sixGap P-e) P (ls l Bs0) (Dd *> [S0]^^w *> den R 0inf) ->
 dropEnd ka j l Bs0 src R.
Proof.
 intros P K Mod Slot J Str Hi [W W4] ->.
 pose proof (regP ka K) as Rg. fold P in Rg. pose proof (proj1 Rg) as Big.
 pose proof (n_A P Rg) as NA. pose proof (A_big P Rg) as AB. pose proof (L_A P Rg) as LA. fold (scale P) in NA,AB,LA. pose proof (KR_R P Rg) as EK.
 pose proof (proj1 Slot) as E0. pose proof Slot as [_ C]. pose proof (scale_pos P) as Xp.
 set (h:=hK ka) in *.
 assert (Pe:P=(2*P0K ka+2)%nat) by reflexivity.
 assert (Eo:p4 (P0K ka)=scale (P0K ka)) by apply p4_eq. assert (Ep:p4 P=scale P) by apply p4_eq.
 assert (Hv:6*Z.of_N (LpN P)+2<=KR P-3*x+6) by (unfold chargeAt in Hi;lia).
 assert (Jp:(P0K ka+1<=P-j)%nat).
 { pose proof Str as [Top _]. destruct (Nat.le_gt_cases (P0K ka+1) (P-j)) as [Q|Q];[exact Q|exfalso].
   assert (J2:(2<=j)%nat) by (pose proof (Nat2Z.is_nonneg 0);assert ((3<=P0K ka)%nat) by lia;lia).
   destruct j as [|[|j]];[lia|lia|]. cbn [raise] in Top. pose proof (raise_nonneg j (P-1-1)) as Rn. pose proof (scale_pos (S (P-1))) as Q1.
   replace (S (P-1)) with P in * by lia. unfold lowStart in Top. rewrite !scaleS in Top. lia. }
 pose proof (scale_mono (P0K ka) (P-j) ltac:(lia)) as Lm. pose proof (LpN_Z (P-j)) as Lz. fold (scale (S (P-j))) in Lz. rewrite scaleS in Lz.
 pose proof (scale_mono (P0K ka) P ltac:(lia)) as Lm2. pose proof (LpN_lin (P-j)) as Lp5.
 assert (B1:p4 (P0K ka)+2<=6*Z.of_N (LpN (P-j))+2) by lia.
 assert (B2:p4 (P0K ka)+2<=KR P-3*x+6) by lia.
 assert (B3:KR P-3*x+6+3*scale P<=64*p4 P).
 { rewrite Ep. pose proof (raise_nonneg j P). destruct Str as [Top _]. unfold lowStart,chargeAt in Top. lia. }
 assert (B4:6*Z.of_N (LpN P)+2+3*scale P<=64*p4 P) by (rewrite Ep;lia).
 pose proof (slot_visit goodE res_goodE P h x a b e j (p4 (P0K ka)+2) (64*p4 P) Rg (proj1 (drops_h ka K)) J (fam_base ka x K Mod) Slot Str
   B1 B2 B3 B4) as Vis.
 destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Vis as (Fl & Ch & (Nl & T8 & Tm & Mk) & Hd).
 destruct Fl as (Lw & W6 & V6 & Hn & Sum & Tn & _). pose proof (upper_square ka K) as Up. fold P in Up.
 destruct (drop_walk ka _ j ws q n T v w R ltac:(fold P;lia) ltac:(fold P;lia) Hn Nl ltac:(unfold marginSize in Tn;lia) T8 Tm V6 Up ltac:(fold P;lia) ltac:(fold P;lia) W W4 Ch)
   as (g & p & rest & Rt & Pj & Bg & Rg0 & HR & Wp & Run). fold P in Pj.
 destruct (marker_trail ka (p4 (P0K ka)) ws v g Rt V6 W6 Mk ltac:(lia)) as (hd & vs & Eh & Lv & Bv & Gap).
 inversion Bv as [|? ? Bh Bvs]; clear Bv.
 exists hd. exists vs. exists g. exists p. exists rest. exists Rt. exists (Z.to_N v::leftOf ws).
 split;[rewrite Lv;exact Lw|]. split;[rewrite Eh;rewrite lin3e0_fastphi.LpF_eq;fold P;lia|]. split;[exact Bh|]. split.
 { unfold lin3xu9_route.dropsRear. fold P. split;[lia|]. split;[lia|]. split;[exact Bvs|]. split;[exact Bg|]. split;[exact Rg0|]. exact (conj HR Wp). }
 split.
 { constructor;[lia|]. unfold leftOf. apply Forall_rev,Forall_map. revert W6. apply Forall_impl. intros z Hz. lia. }
 split;[exact Gap|]. exact (Run (ls l Bs0)).
Qed.
Theorem base_drops ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 352*4^Z.of_nat (PK ka)<15*deficit ka i (2+t)<=480*4^Z.of_nat (PK ka) ->
 forall l w R,gapSize ka w -> exists j,(j<=1)%nat /\ dropEnd ka j l (btoks (blocks ka i t)) (before_merge ka i t w l (den R 0inf)) R.
Proof.
 intros K V Data [Lo Hi] l w R W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 change (352*scale P<15*chargeAt P x) in Lo. change (15*chargeAt P x<=480*scale P) in Hi.
 destruct (drops_h ka K) as [H2 H4]. fold P in H4. pose proof (scale_pos P) as Xp.
 assert (St:exists j,(j<=1)%nat /\ onStrip P j x).
 { destruct (Z_le_gt_dec (15*chargeAt P x) (472*scale P)) as [A|A];[exists 0%nat|exists 1%nat];(split;[lia|]);unfold onStrip,lowStart;cbn [raise];
   replace (S (P-1)) with P by lia;rewrite ?scaleS;split;lia. }
 destruct St as (j & J & St). exists j. split;[exact J|].
 assert (F4:(4<=4096)%N) by lia. assert (Jh:(hK ka+j<P)%nat) by lia.
 refine (slot_drops ka x (exS P (Z.to_N x)) (exN P (Z.to_N x)) 4 j (btoks (blocks ka i t)) l w R _ K Mod (conj F4 C) Jh St Hi W _).
 unfold before_merge,pos,Arr,trainS,sixGap. fold P x. rewrite lin3e0_fastphi.LpF_eq,?Nat2N.id. reflexivity.
Qed.

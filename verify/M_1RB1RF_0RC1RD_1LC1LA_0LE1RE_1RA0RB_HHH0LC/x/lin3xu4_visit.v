From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d28_dd lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e772_res lin3e774_tail lin3e767_cross lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e772_index lin3e38_lvl lin3e38_win lin3e38_k2 lin3x05_good lin3e775_drop lin3e525_tick lin3e775_base lin3e775_seed lin3e775_clock lin3e775_law lin3e775_room lin3e775_child lin3e777_clock lin3e777_path lin3e777_bill lin3e777_child.
From L3 Require Import lin3e775_short lin3e775_fit lin3e775_finish lin3e775_walk lin3e38_sz lin3b1_jump lin3e20_zone lin3e35_hcr lin3e774_land lin3e774_third.
From L3 Require Import lin3r_rules lin3r13_psi.
From L3 Require lin3exk_contact lin3e16_turn lin3e0_fastphi.
Local Open Scope Z_scope.

(* lin3xu4_visit: THE SHORTER CHILD AS A VISIT-LEVEL PART FOR THE OTHER RESIDUE OF THE PRICE (lin3xu4).  No route, no level, no margin in any statement.
   lin3xt9_core.visitA is the same visit: same register pos P a b, same slot ddSlot P x e a b, same price band 352 X < 15 A <= 472 X, same conclusion word for word.
   The ONLY difference is the digit form of the three seeds T = c X - A (c = 24, 28, 32):
     visitA (root, row three): lin3e774_land.good,  the digits of T itself are a legal word;
     here (merge at pair two): lin3v04_land.goodE, T + 4 = 32 mod 64 and the digits of T + 4 are a legal word.
   seeds_apart: no seed is both, so neither theorem is an instance of the other; visit_either is the one statement for both residues. *)
From L3 Require Import lin3e775_bill lin3v04_land lin3xt9_core.
From L3 Require lin3xh4_merge lin3v04_base lin3e35_wok lin3e213_pair lin3e92_inv lin3e9_inv.
From L3 Require Import lin3xu4_drop.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.
Definition seedE P h x (c:Z) := let T:=c*scale P-chargeAt P x in digits P h T /\ (0<=T -> goodE P h T).
Definition seedsE P h x := seedE P h x 24 /\ seedE P h x 28 /\ seedE P h x 32.
Lemma low_three M T : (3<=M)%nat -> (T mod 64=28)%N -> ~okW (lowW T M).
Proof.
 intros L R O. pose proof (short_word M 3 T L O) as O3. rewrite lin3r20_jumpc.lowW_mod in O3. change (4^N.of_nat 4)%N with 256%N in O3.
 assert (E:(T mod 256=28 \/ T mod 256=92 \/ T mod 256=156 \/ T mod 256=220)%N).
 { pose proof (N.div_mod T 256 ltac:(lia)). pose proof (N.div_mod T 64 ltac:(lia)). pose proof (N.mod_upper_bound T 256 ltac:(lia)). lia. }
 destruct E as [E|[E|[E|E]]];rewrite E in O3;vm_compute in O3;tauto.
Qed.
Lemma seeds_apart p h x : (2<=p)%nat -> good p h x -> goodE p h x -> False.
Proof.
 intros P2 (_ & X & (_ & _ & _ & _ & W & _) & _) (_ & _ & _ & _ & (M & _)).
 refine (low_three (S p) (Z.to_N x) ltac:(lia) _ W). clear - M.
 pose proof (N.div_mod (Z.to_N x+4) 64 ltac:(lia)). pose proof (N.div_mod (Z.to_N x) 64 ltac:(lia)). pose proof (N.mod_upper_bound (Z.to_N x) 64 ltac:(lia)). lia.
Qed.
Section Twin.
Variables (P h:nat) (x:Z) (a b e:N).
Local Notation G := (sixGap P-e)%N.
Hypothesis Rg : RegSz P.
Hypothesis H2 : (2<=h)%nat.
Hypothesis Lg : (4*h+10<=P)%nat.
Hypothesis Sd : seedsE P h x.
Hypothesis E0 : (e<=4096)%N.
Hypothesis High : overPrice P x.
Hypothesis C : contactData P x G a b.

Lemma twin_size : (4*N.of_nat (2*P+1)+7<=4^N.of_nat h)%N.
Proof.
 destruct Sd as [[(_ & d0 & z0 & _ & _ & _ & M) _] _].
 apply N2Z.inj_le. rewrite p4_NZ. unfold marginSize,scale in M. lia.
Qed.
Lemma twin_drop :
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\
 forall l rr,pos P a b G P l rr -[tm]->* freshAt (P+(P-n)) n T v l rr.
Proof.
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 destruct Sd as [[D Good] _].
 change (24*scale P-chargeAt P x) with (lowStart P x) in D,Good.
 assert (J:clock P (lowStart P x) 0 P (lowAim P a G)).
 { rewrite E. apply first_clock. unfold lowStart. unfold overPrice in High. lia. }
 pose proof (proj1 D) as S0.
 pose proof (lin3xh4_merge.seek_runE P h _ D Good P O P a b G J ltac:(lia) ltac:(lia) ltac:(lia)
   ltac:(lia) B (proj1 (proj2 C)) ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F. exact F.
Qed.
Lemma twin_room n T v : let t:=(P-n)%nat in let q:=(P+t)%nat in
 firstBand P x -> stopped P h (lowStart P x) n T v ->
 0<=T+scale (S q) /\ (completeE h n q (Z.to_N (T+scale (S q))) \/ lin3e775_short.complete h n q (Z.to_N (T+scale (S q)))).
Proof.
 intros t q Band Stop. unfold firstBand in Band.
 destruct Stop as (L & Left & C0 & Neg & Bound & Rest). fold t q in C0,Bound,Rest. rename C0 into Ck. clear C. rename Ck into C.
 destruct Sd as [_ [[D Good] _]].
 pose proof (scale_pos P) as X.
 specialize (Good ltac:(lia)). destruct Good as (_ & X0 & Sl & _ & En).
 pose proof (proj1 D) as Big. unfold marginSize in Neg.
 assert (F:T+scale (S q)+4<scale (S q)) by lia.
 destruct C as (E & _ & A).
 destruct (Nat.eq_dec t O) as [Z|B].
 - rewrite Z in A. change (T=lowStart P x) in A.
   assert (U:q=P) by (unfold q;lia).
   assert (Y:n=P) by lia. rewrite U in F. rewrite U,Y.
   replace (T+scale (S P)) with (28*scale P-chargeAt P x) in F |- *
      by (rewrite scaleS;unfold lowStart in A;lia).
   split;[lia|]. left. exact (narrow_firstE P h _ P X0 Sl En ltac:(lia) ltac:(lia) ltac:(lia) F).
 - specialize (Bound B).
   assert (J:scale (S (S (S n)))<=scale (S q)) by (unfold scale;apply Z.pow_le_mono_r;unfold q;lia).
   rewrite (scaleS (S (S n))), (scaleS (S n)), (scaleS n) in J.
   pose proof (scale_pos n). rewrite scaleS in Bound.
   assert (Enough:8*scale n<=15*(T+scale (S q))) by lia. split;[lia|]. right.
   rewrite (proj2 (Nat.eqb_neq _ _) B) in A. destruct A as (m & M & V).
   refine (narrow_laterE P h _ t n q _ m X0 Sl E ltac:(lia) ltac:(lia)
     ltac:(unfold q;lia) Enough ltac:(lia) M _).
   assert (W:scale (S q)=scale t*scale (S P)) by (rewrite <-scale_add;f_equal;unfold q;lia).
   rewrite W,(scaleS P). unfold lowStart in V. nia.
Qed.
Lemma twin_low : firstBand P x ->
 let '(n,T,v):=priceSeek P x in stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intro Band. pose proof twin_drop as Z.
 destruct (priceSeek P x) as [[n T] v] eqn:W.
 destruct Z as [Stop Run]. split;[exact Stop|].
 set (q:=(P+(P-n))%nat) in *.
 destruct (twin_room n T v Band Stop) as [Good Cl]. fold q in Good,Cl.
 assert (H:(2<=h<n)%nat) by (pose proof (proj1 Stop);lia).
 destruct Stop as (L & _ & _ & _ & _ & _ & D & A). fold q in D,A.
 destruct (child_top q ltac:(unfold q;lia)) as (Ok & Len & _ & Id & _).
 pose proof twin_size as Size.
 set (g0:=Z.to_N (reserve q T)) in *.
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord q))+Z.of_N g0+Z.of_nat (hdd true)=
   -T-2*Z.of_nat q-6).
 { change (cellsW (childWord q)) with (kapG 3 q). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. change (hdd true) with O. lia. }
 pose proof (scale_pos n) as N0.
 assert (Fin:exists ii m,bill q n T true (T+scale (S q)) ii m /\ forall g l rr,(4100<=g)%N ->
   live n true (childWord q) g0 2 v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v ii m g l rr).
 { destruct Cl as [Cl|Cl];
   [exact (finish_childE P h q n T true _ (childWord q) g0 2 v H Size ltac:(unfold q;lia) ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A Good Cl B)
   |exact (finish_child P h q n T true _ (childWord q) g0 2 v H Size ltac:(unfold q;lia) ltac:(unfold q;lia) Ok Len Id ltac:(unfold g0;lia) A Good Cl B)]. }
 destruct Fin as (i & m & Cost & Path).
 exists i,m. split;[exact Cost|]. intros g l rr U.
 eapply evstep_progress_trans;[exact (Run l (Dd *> [S0]^^(N.to_nat g) *> rr))|].
 unfold freshAt. replace (Z.to_nat (reserve q T)) with (N.to_nat g0) by (unfold g0;lia).
 exact (Path g l rr U).
Qed.
Lemma twin_shortseed : let Y:=lowStart P x+scale (S P) in ~firstBand P x -> switchBand P x ->
 shiftE P h Y /\ 15*Y<8*scale P /\ 8*scale P<=15*(Y+scale (S P)) /\ Y<scale (S P).
Proof.
 intros Y Lo Hi. unfold firstBand in Lo. unfold switchBand in Hi.
 pose proof (scale_pos P).
 assert (Y1:Y=28*scale P-chargeAt P x) by (unfold Y,lowStart;rewrite scaleS;lia).
 assert (Y2:Y+scale (S P)=32*scale P-chargeAt P x) by (rewrite scaleS;lia).
 split;[|rewrite scaleS;lia].
 split;[pose proof Rg as [? _];lia|].
 destruct Sd as [_ [[D28 G28] [_ G32]]].
 rewrite <-Y1 in D28,G28.
 split;[exact D28|]. split;[exact G28|].
 rewrite Y2. apply G32. lia.
Qed.
Theorem twin_visit : switchBand P x ->
 let '(n,T,v):=priceSeek P x in stopped P h (lowStart P x) n T v /\ shorter P a b G n T v.
Proof.
 intro Band.
 destruct (Z_le_dec (15*chargeAt P x) (412*scale P)) as [Low|High2];[exact (twin_low Low)|].
 pose proof twin_drop as Z.
 rewrite (instant_drop _ _ High2) in Z |- *.
 destruct Z as [Stop Run]. split;[exact Stop|].
 unfold shorter. unfold stopped in Stop. cbv zeta in Stop.
 replace (P+(P-P))%nat with P in * by lia.
 set (T:=lowStart P x) in *.
 set (v:=KR P-3*x+6) in *.
 destruct Stop as (L & _ & _ & _ & _ & _ & D & A).
 destruct (child_top P ltac:(lia)) as (Ok & Len & _ & Id & _).
 pose proof twin_size as Size.
 set (g0:=Z.to_N (reserve P T)) in *.
 assert (B:Z.of_nat 2+Z.of_N (cellsW (childWord P))+Z.of_N g0= -T-2*Z.of_nat P-6).
 { change (cellsW (childWord P)) with (kapG 3 P). unfold g0. rewrite Z2N.id by lia.
   unfold reserve. lia. }
 destruct (twin_shortseed High2 Band) as (Good & Def & Slope & U).
 fold T in Good,Def,Slope,U.
 assert (J:through h P P (childWord P) g0).
 { refine (run_shortE P h _ Good P O P (childWord P) g0 _ ltac:(lia) ltac:(lia) Ok Len Id
     ltac:(unfold g0;lia) _ _).
   - rewrite A. exact (first_clock _ _ Def).
   - rewrite A. exact Slope.
   - rewrite A. exact U. }
 destruct (finish_switch P h P P T _ (childWord P) g0 2 v ltac:(lia)
   Size ltac:(lia) ltac:(lia) ltac:(unfold g0;lia) A J B)
   as (i & m & Cost & Path).
 exists i,m. split;[exact Cost|]. intros g l rr U0.
 eapply evstep_progress_trans;[exact (Run l (Dd *> [S0]^^(N.to_nat g) *> rr))|].
 unfold freshAt. replace (Z.to_nat (reserve P T)) with (N.to_nat g0) by (unfold g0;lia).
 exact (Path g l rr U0).
Qed.
End Twin.
Theorem visitE P h x a b e :
 RegSz P -> (2<=h)%nat -> (4*h+10<=P)%nat -> seedsE P h x -> ddSlot P x e a b -> bandA P x ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\ shorter P a b (sixGap P-e) n T v.
Proof. intros Rg H2 Lg Sd [E0 C] [High Band]. exact (twin_visit P h x a b e Rg H2 Lg Sd E0 High C Band). Qed.
Theorem visit_either P h x a b e :
 RegSz P -> (2<=h)%nat -> (4*h+10<=P)%nat -> seeds P h x \/ seedsE P h x -> ddSlot P x e a b -> bandA P x ->
 let '(n,T,v):=priceSeek P x in
 stopped P h (lowStart P x) n T v /\ shorter P a b (sixGap P-e) n T v.
Proof. intros Rg H2 Lg [Sd|Sd];[exact (visitA P h x a b e Rg H2 Lg Sd)|exact (visitE P h x a b e Rg H2 Lg Sd)]. Qed.

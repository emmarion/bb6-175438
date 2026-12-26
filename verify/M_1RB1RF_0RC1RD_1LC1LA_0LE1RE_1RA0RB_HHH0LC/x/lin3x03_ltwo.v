From BusyCoq Require TM.
From L3 Require lin3e221_blocks lin3e257_budget lin3e368_origin lin3e395_band lin3f27_link lin3h92_meter lin3h94_fold lin3h94_tail lin3h96_gap lin3h96_walk lin3i03_fold lin3i03_front lin3i03_lead lin3i39_tail lin3i42_link lin3v20_cross2 lin3x03_tape.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e36_resK lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation slack := lin3x03_tape.slack.
Definition frTwo (u:nat) : lin3f27_link.front := if Nat.even u then lin3f27_link.FE else lin3f27_link.FV.
Lemma tight_full ka i t : 2<=t -> (0<=4*Z.of_nat i-6-8*Z.of_nat (S t-2))%Z ->
 (2^pK ka<=1280*Yq ka i t)%Z -> (4*2^pK ka<=3840*Yq ka i (S t))%Z.
Proof.
 intros T E H. unfold Yq in *. rewrite !lin3e83_law.p2_pow in *.
 replace (S t-2) with (S (t-2)) in * by lia. rewrite Nat2Z.inj_succ in *. rewrite Z.pow_succ_r by lia.
 replace (4*Z.of_nat i-6-8*Z.of_nat (t-2))%Z with ((4*Z.of_nat i-6-8*Z.succ (Z.of_nat (t-2)))+8)%Z in H by lia.
 rewrite Z.pow_add_r in H by lia. change (2^8)%Z with 256%Z in H.
 assert (C:(0<=cqK ka)%Z) by (unfold cqK,lin3e83_law.uK;pose proof (Z.pow_nonneg 4 (Z.of_nat ka) ltac:(clear;lia)) as W;revert W;clear;generalize (4^Z.of_nat ka)%Z;intros;lia).
 pose proof (Z.pow_nonneg 1021 (Z.of_nat (t-2)) ltac:(lia)) as A.
 pose proof (Z.pow_nonneg 2 (4*Z.of_nat i-6-8*Z.succ (Z.of_nat (t-2))) ltac:(lia)) as B.
 pose proof (Z.mul_nonneg_nonneg _ _ (Z.mul_nonneg_nonneg _ _ C A) B) as Y.
 revert H Y. generalize (cqK ka),(1021^Z.of_nat (t-2))%Z,(2^(4*Z.of_nat i-6-8*Z.succ (Z.of_nat (t-2))))%Z,(2^pK ka)%Z.
 intros c a b w H Y.
 replace (1280*(1479*c*a*(b*256)))%Z with (484638720*(c*a*b))%Z in H by ring.
 replace (3840*(1479*c*(1021*a)*b))%Z with (5798626560*(c*a*b))%Z by ring. lia.
Qed.
Theorem exitF_two (o:bool) n Fb Q Rr c :
 let ka:=level n in let k:=lin3h05_origin.pairsO o Q in
 let j:=lin3e227_relay.nextEight (lin3h05_origin.indexO o Q+8) in
 let d:=lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q))) in
 let u:=lin3h94_tail.turnsLeftO o (S n) (S k) in
 Nat.even (S n)=true -> lin3h94_tail.leftCountO o (S n)=1 ->
 lin3h05_origin.first_dateO o ka<=Q ->
 2*lin3h05_origin.pairsO o (S Q)<=lin3e137_cnt.cntA (S n) o ->
 lin3e36_resK.fitsK ka (lin3e368_origin.pairBase ka o k+10) ->
 lin3e221_blocks.enables ka j d -> ~lin3e221_blocks.enables ka (j+2) (S d) ->
 (4*2^pK ka<=3840*Yq ka j (2+S d))%Z -> 4<=u ->
 lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists dst,c -[tm]->+ dst /\
  lin3x03_tape.enteredF (lin3e395_band.initial_width (S n) Fb) (S n) (frTwo u)
   (2*PK ka+6+u*(PK ka+3)+S d+slack (frTwo u)) 3 Rr dst.
Proof.
 intros ka k j d u Ev Lc FD Count Fit En Bad Full U4 Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c FD Count Fit En Bs) as (c0 & Run2 & Xc).
 pose proof Xc as (Gt & _).
 destruct Xc as (G & s & x & C & Bound & Sl).
 destruct (lin3h94_tail.tail_gen o n Q _ _ Rr c0 FD Count Fit Bad Full Sl) as (c1 & R1 & Tl).
 pose proof (lin3h94_fold.slot_line o ka Q FD) as I. cbv zeta in I.
 assert (N0:2*S k+4<=lin3e137_cnt.cntA (S n) o).
 { clear - Count. unfold k,lin3h05_origin.pairsO in *. destruct o;cbn [lin3e368_origin.origin] in *;lia. }
 destruct (lin3i03_fold.met_final_foldO o n Fb (S k) _ _ _ _ c1 Ev Lc I N0 Tl) as (c2 & R2 & F).
 destruct (lin3i03_lead.met_pass_frontO o n Fb (S k) _ _ _ _ c2 Ev Lc F) as (mid & R3 & Fr).
 assert (K3:3<=ka) by (unfold ka,level;clear;lia).
 destruct (lin3h96_gap.crossing_gap ka _ _ s x K3 Gt En C) as (Wb & Rw).
 destruct (lin3i03_front.met_pass_trail (lin3e395_band.initial_width (S n) Fb) o n Fb Q _ Rr mid Ev Lc FD
   Count En Bad Full U4 Wb Fr) as (dst & q & R4 & Sz & Pd).
 rewrite Rw in Pd. fold ka in Sz,Pd.
 change (lin3h94_tail.turnsLeftO o (S n) (S (lin3h05_origin.pairsO o Q))) with u in Sz,Pd.
 change (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO o Q)))) with d in Sz.
 exists dst. split.
 - exact (progress_evstep_trans _ _ _ _ (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Run2
     (evstep_progress_trans _ _ _ _ R1 R2)) R3) R4).
 - unfold lin3x03_tape.enteredF,frTwo. unfold lin3i03_front.passedM,lin3h96_walk.deadR in Pd.
   revert Sz Pd. generalize (u*(PK ka+3)). intros v Sz Pd.
   destruct (Nat.even u);cbn [lin3x03_tape.slack];
    match goal with |- context[lin3i42_link.stateG _ _ _ ?a] => replace a with q by (clear - Sz;lia) end;exact Pd.
Qed.
Section Two.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S kk)).
Definition qeTwo : nat := 2*PK ka+6+u2*(PK ka+3)+S dd.
Definition twoBand : Prop :=
 lin3e221_blocks.enables ka jj dd /\ ~lin3e221_blocks.enables ka (jj+2) (S dd) /\
 ((2^pK ka<=1280*Yq ka jj (2+dd))%Z \/ (4*2^pK ka<=3840*Yq ka jj (2+S dd))%Z).
Lemma band_full : (2^pK ka<=1280*Yq ka jj (2+dd))%Z \/ (4*2^pK ka<=3840*Yq ka jj (2+S dd))%Z -> (4*2^pK ka<=3840*Yq ka jj (2+S dd))%Z.
Proof.
 intros [H|H];[|exact H]. apply (tight_full ka jj (2+dd));[clear;lia| |exact H].
 unfold lin3e227_relay.nextEight,lin3e227_relay.twoExtra,lin3h05_origin.indexO,lin3h05_origin.countO.
 cbn [lin3e368_origin.origin]. clear. lia.
Qed.
End Two.

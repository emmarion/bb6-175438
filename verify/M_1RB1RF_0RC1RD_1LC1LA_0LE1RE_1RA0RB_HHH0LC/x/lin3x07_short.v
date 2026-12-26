From L3 Require lin3e134_tok lin3e221_blocks lin3e224_class lin3e257_budget lin3e308_gate lin3e308_test lin3e395_band lin3e787_stop lin3f27_link lin3h92_meter lin3h94_tail lin3v04_band lin3v20_room lin3v20_tail4 lin3x03_tape lin3x07_site lin3x07_sser lin3x07_ssite lin3x07_strail.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin lin3e137_cnt.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Section Short.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields).
Local Notation ka := (level n).
Local Notation QL := (lastTurnL ka).
Local Notation kk := (lin3h05_origin.pairsO true QL).
Local Notation jj := (lin3e227_relay.nextEight (lin3h05_origin.indexO true QL+8)).
Local Notation dd := (lin3e227_relay.twoExtra (S (S (lin3h05_origin.countO true QL)))).
Local Notation hh := (S (S kk)).
Local Notation u2 := (lin3h94_tail.turnsLeftO true (S n) (S (S kk))).
Definition qeShort : nat := 3*PK ka+10+u2*(PK ka+3)+dd.
Definition twoShort : Prop :=
 lin3e221_blocks.enables ka jj dd /\ lin3e221_blocks.enables ka (jj+2) (S dd) /\
 (601*Yq ka (jj+2) (2+S dd)<=103*2^pK ka)%Z /\ (3*2^pK ka<20*Yq ka (jj+2) (2+S dd))%Z.
Lemma date_large : lin3h05_origin.first_dateO true ka<=QL -> lin3e224_class.largeExp ka jj dd.
Proof. exact (lin3v20_tail4.large_line true n QL). Qed.
Lemma short_bandO : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort -> lin3x07_ssite.shortBandO n true QL.
Proof.
 intros K FD (_ & _ & Hi & Lo). unfold lin3x07_ssite.shortBandO. cbv zeta.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (lin3e92_inv.valOKh_exp ka ltac:(clear - K;lia) _ _ V) as E.
 destruct (lin3v04_band.deficit_Y ka (jj+2) (2+S dd) ltac:(clear - K;lia) ltac:(clear;lia) E) as (z & Z0 & U & H3 & ->).
 rewrite Z0 in Lo,Hi.
 split.
 - exact (lin3v04_band.edge_low _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Lo).
 - exact (lin3v04_band.edge_high _ _ z _ (proj1 (lin3e134_tok.A_big ka ltac:(clear - K;lia))) (lin3e134_tok.u_le ka ltac:(clear - K;lia)) U H3 Hi).
Qed.
Lemma short_spec : 7<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort ->
 lin3e787_stop.stopSpec ka jj dd lin3e787_stop.MergeTwo.
Proof.
 intros K FD (A & B & _ & Lo). cbv beta iota zeta delta [lin3e787_stop.stopSpec].
 split;[exact A|]. split;[exact B|]. intro M.
 pose proof (lin3e308_test.four_valid _ _ _ (date_large FD) (jj+2) (S dd) ltac:(clear;lia)) as V.
 pose proof (proj1 (lin3e308_gate.merge_amount ka (jj+2) (S dd) ltac:(clear - K;lia) V) M) as P.
 unfold lin3e308_gate.amount in P.
 assert (0<2^pK ka)%Z by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 clear - P Lo H. lia.
Qed.
Theorem pass_shortF : ka mod 4=1 -> 9<=ka -> lin3h05_origin.first_dateO true ka<=QL -> twoShort -> Nat.even u2=true ->
 lin3x07_site.passF n (wid n) lin3f27_link.F1 qeShort.
Proof.
 intros Irr K9 FD B Ue FbN Rr c Bs.
 assert (K:7<=ka) by (clear - K9;lia).
 destruct (lin3v20_room.stop_room n Irr K9) as (Ev & Lc & Count & Room2 & Fit & U4 & _).
 pose proof (short_spec K FD B) as Test.
 destruct (lin3x07_ssite.tail_shortO true n FbN QL Rr c FD Count Room2 Fit Test (short_bandO K FD B) Bs)
   as (g & rest & Rt & mid & Run & Pay & H & At & Pr & Rs).
 pose proof B as (_ & Two & _ & _).
 pose proof (proj2 (proj2 Test)) as NoPay.
 destruct (lin3x07_sser.series_shortO true n QL g FD Room2 Two NoPay Pay) as ((Ser & _ & Sm & _) & (_ & Xa & _ & _) & _).
 assert (N0:2*hh+4<=cntA (S n) true) by (clear - Room2;lia).
 assert (U2:4<=u2).
 { destruct (lin3h94_tail.turns_specO true (S n) hh N0) as (_ & L2).
   destruct (lin3h94_tail.turns_specO true (S n) (S hh) ltac:(clear - Room2;lia)) as (_ & L3).
   rewrite Lc in L2,L3. clear - L2 L3 U4. lia. }
 destruct (lin3x07_strail.short_exitO true n FbN hh _ (S (S dd)) g rest Rt Rr mid Ev Lc ltac:(clear - K;lia) Xa N0 Ser
   ltac:(clear;lia) Sm U2 Ue Pay Pr Rs H At) as (dst & Run2 & Md).
 exists dst. exists 3. split;[exact (progress_trans _ _ _ _ Run Run2)|]. split;[left;reflexivity|].
 change (lin3x03_tape.slack lin3f27_link.F1) with 0. rewrite Nat.add_0_r.
 replace qeShort with (3*PK ka+8+u2*(PK ka+3)+S (S dd)) by (unfold qeShort;clear;lia).
 exact Md.
Qed.
End Short.
Lemma turns_two_even n s : level n=4*s+5 -> 9<=level n ->
 Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lastTurnL (level n))))))=Nat.even s.
Proof.
 intros EL K9. set (kk:=lin3h05_origin.pairsO true (lastTurnL (level n))).
 assert (Irr:level n mod 4=1) by (rewrite EL;replace (4*s+5) with (1+(s+1)*4) by (clear;lia);rewrite Nat.Div0.mod_add;reflexivity).
 destruct (lin3v20_room.stop_room n Irr K9) as (_ & Lc & _ & Room2 & _ & _ & _ & U1). cbv zeta in Room2,U1. fold kk in Room2,U1.
 pose proof (lin3v20_room.turns_parity n s EL K9) as T. cbv zeta in T. fold kk in T.
 destruct (lin3h94_tail.turns_specO true (S n) (S (S kk)) ltac:(clear - Room2;lia)) as (_ & E).
 destruct (lin3h94_tail.turns_specO true (S n) (S kk) ltac:(clear - Room2;lia)) as (_ & E1). rewrite Lc in E,E1.
 assert (X:lin3h94_tail.turnsLeftO true (S n) (S kk)=S (lin3h94_tail.turnsLeftO true (S n) (S (S kk)))) by (clear - E E1 U1;lia).
 rewrite X in T. rewrite Nat.even_succ,<-!Nat.negb_even in T. revert T.
 destruct (Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S kk)))),(Nat.even s);cbn;congruence.
Qed.

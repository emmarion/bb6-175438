From BusyCoq Require TM.
From L3 Require lin3e292_choose lin3e292_end lin3e368_origin lin3e77_real lin3w_wipe.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e41_tow lin3e366_train lin3e227_relay lin3e281_clear lin3e20_zone lin3e279_rows lin3b2_rle lin3r_round lin3e13_turn lin3h05_origin lin3h07_young lin3e233_train lin3h07_free lin3e233_mark lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e52_even lin3h25_all lin3e583_pass lin3e582_path lin3e42_fast lin3e626_kind lin3e626_leaf lin3e626_direct lin3e620_light lin3e529_install lin3h07_all lin3h08_path lin3h09_side lin3e20_asc lin3e292_room.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque cleared zoneT roomAtO.
Definition farK n Fb (s:suffixKind) p Q z c :=
 exists R, suffix s p=den R 0inf /\ freeAtT n Fb R Q z c.
Lemma near_kind n Fb s p Q h a p0 z b w c :
 lin3e368_origin.origin true<=Q -> roomAtO true n (Q+h-1) ->
 lin3e583_pass.routeActions (upperP (level n)) (atDateO true (level n)) Q h a p0 z b p0 w ->
 farK n Fb s p Q z c ->
 exists dst, c -[tm]->* dst /\ farK n Fb s p (Q+h) w dst.
Proof.
 intros O Room Route (R & Far & Free). rewrite <-free_true in Free.
 destruct (free_actionsO true n Fb R Q h a p0 z b w c O Room Route Free) as (dst & Run & A).
 exists dst. split;[exact Run|]. rewrite free_true in A. exists R. exact (conj Far A).
Qed.
Theorem exit_kind n Fb Q d ds row t c s p P :
 let ka:=level n in let rr:=balanceAt ka (17+8*Q) (2+2*Q) in
 let q:=child_size (d::ds) in let rho:=bres (leafReading (d::ds) (row::t) rr) in
 dP d=upperP ka -> RegA P -> q=S (Pnx P) -> directGuard s p q ->
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 shortPath d ds row t rr ->
 farK n Fb s p Q (zoneT (d::ds) (row::t) []) c ->
 exists a dst, (2<=a)%N /\ payBand p q (N.to_nat (a-2)) /\ c -[tm]->+ dst /\
  farK n Fb (nextKind s rho) (nextSize s p q rho) (S Q)
    (zoneT (d::ds) (cleared (d::ds) (row::t) rr a) []) dst.
Proof.
 intros ka rr q rho E Reg Child G Young Room H (R & Far & Free).
 destruct (path_stopT n Fb R Q d ds row t c E H Free) as (mid & Path & u & x & Carry & Stop).
 destruct (direct_closed s p _ _ _ _ _ _ _ _ G Far (lin3e620_light.short_light _ _ _ _ _ P Reg Child H) Stop)
   as (R' & R0 & Bs & b & a & Tail & Band & Low & Ge & Min & Run & Gap).
 exists a.
 rewrite <-(lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 rewrite <-(cleared_runs _ _ _ _ _ (upperP ka)) in Gap.
 destruct (shift_roomO true n Fb Q u x Bs (repeat Tp (S (N.to_nat (b-2)))) _ R' _
    Young Room Carry Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[exact Low|]. split;[exact Band|]. split.
 - refine (progress_trans _ _ _ _ Path (progress_trans _ _ _ _ Run _)).
   unfold Walk. unfold lin3w_wipe.CHr in Move. rewrite left_true in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
 - exists R'. rewrite free_true in F. exact (conj Tail F).
Qed.
Lemma blank_plain n Fb p Q z c :
 farBlank n Fb false (S (S p)) Q z c -> farK n Fb PlainB p Q z c.
Proof.
 intro H. destruct (H 0) as (_ & R & Far & Free). exists R. split;[|exact Free].
 unfold farSide in Far. cbn [suffix]. rewrite <-Far.
 rewrite <-(lin3e77_real.WOv_fzB (S p) 0inf) by lia. reflexivity.
Qed.
Lemma blank_death n Fb p Q z c :
 farBlank n Fb true (S (S p)) Q z c -> farK n Fb DeathTrain p Q z c.
Proof.
 intro H. destruct (H 0) as (_ & R & Far & Free). exists R. exact (conj Far Free).
Qed.
Lemma free_violet n Fb p R Q z c :
 lin3e52_even.fzV (p+2) 0inf=den R 0inf -> freeAtT n Fb R Q z c -> farK n Fb FrozenV p Q z c.
Proof.
 intros Far Free. exists R. split;[|exact Free]. cbn [suffix].
 replace (S (S p)) with (p+2) by lia. exact Far.
Qed.
Lemma guard_three s p q e :
 22<=e -> e+6<=q -> q<=2*e-5 ->
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 directGuard s p q.
Proof.
 intros A B C [(-> & E)|[(-> & E)|(-> & E)]];cbn [directGuard];
  unfold separation,lin3e233_mark.scales3;lia.
Qed.
Lemma next_three s p q rho e :
 ((s=PlainB /\ p+2=e) \/ (s=DeathTrain /\ p+2=e) \/ (s=FrozenV /\ p=e)) ->
 let s':=nextKind s rho in let p':=nextSize s p q rho in
 (s=DeathTrain /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=PlainB /\ Nat.even rho=true /\ s'=DeathTrain /\ p'+2=e+q+1) \/
 (s=PlainB /\ Nat.even rho=false /\ s'=FrozenV /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=true /\ s'=PlainB /\ p'+2=e+q+3) \/
 (s=FrozenV /\ Nat.even rho=false /\ s'=DeathTrain /\ p'+2=e+q+3).
Proof.
 intros [(-> & E)|[(-> & E)|(-> & E)]];cbn [nextKind nextSize];
  unfold lin3e292_choose.sizeAt,lin3e292_choose.heightAt,lin3e292_choose.widthAt,lin3e292_end.extent,
    lin3e366_train.sizeD,lin3e233_train.z3;
  destruct (Nat.even rho);cbn [negb];intuition lia.
Qed.

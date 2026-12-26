From L3 Require lin3e105_skel lin3e11_inv lin3e20_zone lin3e306_gap lin3e41_tow lin3e42_fast lin3e51_wakef lin3e525_tick lin3e536_flow lin3e570_row lin3e570_slots lin3e572_start lin3e594_prefix lin3e640_stop lin3e725_tag lin3e737_ramp lin3e93_sweep lin3h100_tail lin3h100_zone lin3i41_bridge lin3i41_tenf lin3i41_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e11_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e51_wakef lin3e93_sweep lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e306_gap lin3e42_fast lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e306_gap.
Local Open Scope nat_scope.
Local Notation between := lin3h100_zone.between.
Local Notation atTen := lin3e640_stop.atTen.
Local Notation pairRow := lin3i41_zone.pairRow.
Local Notation rN := lin3e105_skel.rN.
Local Open Scope nat_scope.
Definition elevenWord (f:ldat) (r:Z) (v:nat) (w:list lev) : Prop :=
 let T:=dP f in let C:=Pnx T in let p:=2*T+3 in
 let gs:=lin3e11_inv.gapsOf T (lin3e570_row.rowList f r 10) in
 let y:=lin3e570_slots.feeAt f r 7 in
 let g:=lin3e570_slots.savedAt f r 7 (lin3e570_slots.keptAt f r 3) in
 let u:=lin3e570_slots.sentAt f r 3 (N.of_nat v) in
 w=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton C u /\
 length gs=5 /\ 128<=T /\ Forall (between T T) gs /\
 between T (2*T+6) y /\ (rN y=1 \/ rN y=3) /\ bchk p g=true /\ between T (Pnx T) (g-bneed p)%N /\
 rN (g-bneed p)%N=3 /\
 lin3e536_flow.narrowSeed C u /\ lin3e306_gap.short_gap C u.
Theorem eleven_word f r v w : RegA (dP f) -> atTen f r 3 v w -> pairRow f r w -> elevenWord f r v w.
Proof.
 intros RA (Pw & _ & Tw & NS & SG & _) (V & _ & ((Ya & Yb) & Yr) & _ & Wp & _ & Wr & _ & (Ln & Fg)).
 destruct (lin3i41_bridge.present_row _ _ _ _ Pw) as (G & a & b & E & V2).
 rewrite V in V2. unfold lin3i41_tenf.tenFields in V2. injection V2 as EG Ea Eb. subst G a b.
 assert (L:128<=dP f) by (pose proof (proj1 (proj1 RA));lia).
 destruct (lin3h100_tail.word_between (dP f) _ RA L Wp) as (C1 & B1 & R1).
 unfold lin3e725_tag.pricesFit,lin3e594_prefix.passGaps,lin3e594_prefix.saved in Ln,Fg.
 unfold elevenWord. cbv zeta.
 split;[rewrite E at 1;rewrite Tw;reflexivity|].
 split;[exact Ln|]. split;[exact L|].
 split;[exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between (dP f) g H) Fg)|].
 split;[unfold lin3e737_ramp.halfP in Yb;assert (0<=p4 (2*dP f+6))%Z by (rewrite p4_eq;apply Z.pow_nonneg;lia);unfold lin3h100_zone.between;split;lia|].
 split;[left;exact Yr|]. split;[exact C1|]. split;[exact B1|]. split;[exact (R1 Wr)|exact (conj NS SG)].
Qed.

From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e34_tr lin3e41_tow lin3e530_ledger lin3e551_read lin3e565_seed lin3e569_track lin3e570_row lin3e583_chain lin3e583_pass lin3e626_kind lin3e636_ports lin3e93_sweep lin3h53_stack lin3h62_rows lin3i25_sizes lin3i36_visit lin3i37_bridge lin3i38_kept lin3r_rules.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation present := lin3e570_row.present.
Local Notation routeActions := lin3e583_pass.routeActions.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation stackOver := lin3h53_stack.stackOver.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation kindCase := lin3h62_rows.kindCase.
Local Notation suffix := lin3e626_kind.suffix.
Local Notation nextKind := lin3e626_kind.nextKind.
Local Notation nextSize := lin3e626_kind.nextSize.
Local Notation payBand := lin3e626_kind.payBand.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Fixpoint risenOver (l:rowsT) (qs:list nat) (z t:list lev) : Prop :=
 match l with
 | [] => z=t
 | (d,r,h)::l' =>
    present d r (thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs) z /\
    lin3e551_read.visible z=cutFields d r (h+tcnt l' (List.tl qs)) (List.hd 0 qs) /\
    risenOver l' (List.tl qs) (List.tl z) t
 end.
Theorem tie_actionsN (l:rowsT) : forall qs P g u z t a p,
 tieOK l qs P g u -> stackOver l z t ->
 exists w, routeActions P g u (tcnt l qs) a p z a p w /\ risenOver l qs w t.
Proof.
 induction l as [|[[d r] h] l IH];intros qs P g u z t a p OK St.
 - exists z. cbn [lin3i37_bridge.tcnt routeActions risenOver]. cbn in St. split;[repeat split|exact St].
 - cbn [lin3i37_bridge.tieOK] in OK. destruct OK as (EP & Eu & Eg & RA & Pay & Hq & Fu & OK'). destruct St as (y & O & St').
   destruct (IH (List.tl qs) _ _ _ y t a p OK' St') as (w1 & A1 & Rs1).
   destruct (lin3e583_chain.route_chain d r h _ z y a p a p w1 RA Pay O A1) as (w2 & A2 & O2).
   destruct O2 as (Pz & Ez & Tz).
   destruct (lin3i38_kept.risesK d r _ _ w2 (List.hd 0 qs) a p Hq Fu Pz Ez) as (w3 & A3 & P3 & T3 & V3).
   exists w3. split.
   + subst P u. apply (lin3i37_bridge.actions_ext _ (rowIn d r) g);[intro i;symmetry;apply Eg|].
     cbn [lin3i37_bridge.tcnt]. rewrite lin3i36_visit.third_add in A3.
     exact (lin3e583_pass.route_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ A2 A3).
   + cbn [risenOver]. split;[exact P3|]. split;[exact V3|]. rewrite T3,Tz. exact Rs1.
Qed.
Theorem tie_runN (B:lin3e636_ports.visitState) (l:rowsT) qs P g M u R z t c :
 visitsV P g M B -> tieOK l qs P g u -> stackOver l z t -> B R u z c ->
 u+tcnt l qs<=M -> 0<tcnt l qs ->
 exists w dst, c -[tm]->+ dst /\ B R (u+tcnt l qs) w dst /\ risenOver l qs w t.
Proof.
 intros (_ & Flat & _) OK St H HM Hp.
 destruct (tie_actionsN l qs P g u z t false 0 OK St) as (w & A & Rs).
 destruct (Flat R u z c _ false 0 w HM Hp H A) as (dst & Run & End).
 exists w,dst. exact (conj Run (conj End Rs)).
Qed.
Lemma present_row d r h z : present d r h z ->
 exists G a b, z=lin3e34_tr.lvOf (dP d) (lin3e530_ledger.ledger (dlam d) (dkap d) r h (h/2),G,a,b)::List.tl z /\
  lin3e551_read.visible z=(h/2,G,a,b).
Proof.
 intros (L & _). destruct (lin3e569_track.ledger_shape _ _ _ _ _ _ L) as (G & a & b & t & E & _). subst z.
 exists G,a,b. split;[reflexivity|]. rewrite lin3e551_read.visible_row.
 unfold lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
Local Opaque lin3h22_values.amountAt.
Section Start.
Variables (n:nat) (d2:ldat) (dsc:nat->ldat).
Local Notation C := (Pnx (lin3e223_place.upperP (level n))).
Definition farTen (m:nat) (kd:lin3e93_sweep.kd) (e1:nat) (R:list run) (v:nat) : Prop :=
 let C2:=rowP C (S (S (S m))) in
 exists sk pk tt rho, kindCase kd sk pk tt e1 /\ rho<4 /\ payBand pk (S C2) v /\
  suffix (nextKind sk rho) (nextSize sk pk (S C2) rho)=den R 0inf.
End Start.
